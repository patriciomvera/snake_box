import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 9002902895471056437256) (lf 57349)) (node (lf 1319057) (lf 927848737702264884) (lf 1098979471933276216) (lf 1319057)) (node (lf 1459221259480481796) (lf 963875879145439272) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 14965768212) (lf 1925227) (lf 1925227))) (node (node (lf 9740205152082650513412) (lf 3440955) (lf 129749620129812) (lf 9740205152082650513412)) (node (lf 1400973) (lf 1008919579315667022) (lf 1400973) (lf 1400973)) (node (lf 13893165199) (lf 8264979113515059462196) (lf 13893165199) (lf 13893165199)) (node (lf 7986913395) (lf 1004418176765280294) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224996691971784712) (lf 3473761) (lf 990883183660941348) (lf 1224996691971784712)) (node (lf 64325255864357) (lf 7896071233846752313360) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054346977352) (lf 117660629778496) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577781943) (lf 107758515585092) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 13087408144) (lf 8117396146029278461990) (lf 12550643867)) (node (lf 67624059232299) (lf 8264979100320919928860) (lf 67624059232299) (lf 67624059232299)) (node (lf 1153045214564941984) (lf 9298276025712291807322) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609204256988) (lf 882780298318872584) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1204359) (lf 3326231) (lf 76971719688204) (lf 1204359)) (node (lf 10773348927599102173218) (lf 963877534855512118) (lf 9002956965054864048184) (lf 10773348927599102173218)) (node (lf 127008023060679) (lf 16643981352) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 129755190755348) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3227973) (lf 1098971775351734292) (lf 9597722763)) (node (lf 16040452263) (lf 1117024662070427760) (lf 16040452263) (lf 16040452263)) (node (lf 131956429357200) (lf 119858847760436) (lf 131956429357200) (lf 131956429357200)) (node (lf 16846315731) (lf 860288695843356722) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 3178861) (lf 1098976173398310948) (lf 3422724115)) (node (lf 31339772796951) (lf 8265105194513416765456) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439131) (lf 9298276011418640646208) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 1062958370959122502) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569877) (lf 927831143905607708) (lf 909818390100131878) (lf 51131384569877)) (node (lf 35738222026781) (lf 8265042150715703230492) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 882780300131205128) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 945830694041714696) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 747674509863337996) (lf 2483200005)) (node (lf 127005875298439) (lf 12886237248) (lf 108857557303356) (lf 127005875298439)) (node (lf 4899512329) (lf 6862999539014284247086) (lf 4899512329) (lf 4899512329)) (node (lf 16175177957) (lf 107764957872164) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206980094170578948) (lf 3440975) (lf 107756703416340) (lf 1206980094170578948)) (node (lf 63225878437907) (lf 864770297587630096) (lf 63225878437907) (lf 63225878437907)) (node (lf 14832787653) (lf 123157516910646) (lf 14832787653) (lf 14832787653)) (node (lf 136905641320629) (lf 1098976173398679602) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243022086335799300) (lf 3277173) (lf 129749620326436) (lf 1243022086335799300)) (node (lf 7010591510958326464662) (lf 963856087935942684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567305453124927516) (lf 8855446071655795523656) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980598971) (lf 1004423677276291154) (lf 16980598971) (lf 16980598971))) (node (node (lf 221207) (lf 107214866432040) (lf 8707746001783609655338) (lf 221207)) (node (lf 516155) (lf 9298167905236374257692) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 76972189581324) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 7231889363602151653384) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79187223900077411688054791) (lf 3522863) (lf 7305793435686459179020) (lf 79187223900077411688054791)) (node (lf 1400875) (lf 13826023502) (lf 9002902928456405270596) (lf 1400875)) (node (lf 129206509461643) (lf 9150485876150976970798) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 129755190755364) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 3293529) (lf 1062960569982205972) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 8043591143241168617488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151126) (lf 123157785346106) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147507) (lf 122608834625596) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416376969) (lf 3359103) (lf 134148203937828) (lf 12416376969)) (node (lf 11511308765289750364200) (lf 98966515908636) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778327) (lf 131956025983066) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 1099008064269221996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237135) (lf 138546786926627) (lf 9002893911361545863218) (lf 1237135)) (node (lf 17248559289) (lf 1135006070465789992) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720617126) (lf 1098983321835044876) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227907) (lf 909801896486076424) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548869) (lf 3375377) (lf 1062924286098604040) (lf 548869)) (node (lf 15101075617) (lf 1008905283517022260) (lf 882806687940509752) (lf 15101075617)) (node (lf 1026930679425286276) (lf 1135012667535654952) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 108858027065364) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490004103) (lf 3277117) (lf 91263491948564) (lf 13490004103)) (node (lf 1433647) (lf 981902379597906006) (lf 1433647) (lf 1433647)) (node (lf 16174932169) (lf 105565196386356) (lf 16174932169) (lf 16174932169)) (node (lf 7986896979) (lf 1098983323579875366) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956873) (lf 3162467) (lf 828755793682972708) (lf 9731956873)) (node (lf 64325524299797) (lf 9298023783451228373008) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 136352327729216) (lf 1794139) (lf 1794139)) (node (lf 8121147509) (lf 1062957277017636932) (lf 8121147509) (lf 8121147509))) (node (node (lf 12550627467) (lf 1116982327450206224) (lf 891803990382575654) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 7379562406379015110684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 14965792788) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 74772696432648) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335435) (lf 3473693) (lf 828739301008506892) (lf 1335435)) (node (lf 1368103) (lf 1080963977066709046) (lf 8707854095871248138296) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1008919572671741992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 134155384815636) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3162439) (lf 891810587452260372) (lf 11476787339)) (node (lf 1433745) (lf 702640709391581200) (lf 1433745) (lf 1433745)) (node (lf 12470512453668972421186) (lf 138550545711156) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2007157) (lf 882803389875388466) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 3342701) (lf 909828284765110308) (lf 12013723795)) (node (lf 65424633258007) (lf 8855419019271705673744) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407790235) (lf 123158724870216) (lf 138003407790235) (lf 138003407790235)) (node (lf 140754200461496) (lf 945866978798223434) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 121506572230797) (lf 1008895937198424092) (lf 9002812842170206535722) (lf 121506572230797)) (node (lf 68723570860061) (lf 113260167282716) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 909801897895477256) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 1098953083654012936) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 7231952416195958210572) (lf 13221568645)) (node (lf 1035927981061849222) (lf 981890282822516800) (lf 945866977925742652) (lf 1035927981061849222)) (node (lf 13490512009) (lf 7896017207143898185774) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 108858027065380) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 3162451) (lf 5906071572) (lf 10537246859)) (node (lf 92487031319405306755432466) (lf 963849490866176016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14765670596) (lf 8855446061760190873654) (lf 14765670596) (lf 14765670596)) (node (lf 139104933028069) (lf 101161445589048) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659591) (lf 3375481) (lf 107758045659172) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 1116978477548240924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 117661569302606) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250171) (lf 1099000918718709842) (lf 16846250171) (lf 16846250171))) (node (node (lf 778263) (lf 548904) (lf 828760191998033970) (lf 778263)) (node (lf 1564859) (lf 810743593928343592) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 76972189777932) (lf 15906676933) (lf 15906676933)) (node (lf 17249050817) (lf 8707628889501600137224) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355786375) (lf 3309875) (lf 990868890010189836) (lf 13355786375)) (node (lf 10994736881380318601250) (lf 14631329882) (lf 8707809066472044118084) (lf 10994736881380318601250)) (node (lf 1053955576127045770) (lf 136351119769646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 134155384815652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 3473755) (lf 120952453791764) (lf 13892722831)) (node (lf 31339638579221) (lf 7896026197850478526480) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 8855446063959214129210) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896983) (lf 14965997628) (lf 7986896983) (lf 7986896983))) (node (node (lf 12349341846) (lf 3473791) (lf 765703200144965670) (lf 12349341846)) (node (lf 136901614297269) (lf 8855247889082935050268) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827031) (lf 136354475212896) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 6124949611188743929864) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627507527822) (lf 878300895061114926) (lf 9002956961756329164850) (lf 8191210140627507527822)) (node (lf 581699) (lf 12214255656) (lf 581699) (lf 581699)) (node (lf 8121016361) (lf 14965571604) (lf 8121016361) (lf 8121016361)) (node (lf 3293443) (lf 1062924286098374664) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3522833) (lf 76968230027276) (lf 155659)) (node (lf 352291) (lf 1135014320561684532) (lf 7748524324844804292664) (lf 352291)) (node (lf 98531217821735768226848834) (lf 1008916274136809512) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255266859) (lf 115461539381268) (lf 8255266859) (lf 8255266859))) (node (node (lf 900799099506311300) (lf 3408193) (lf 91265370996756) (lf 900799099506311300)) (node (lf 11142112669538808283150) (lf 1008926174237950042) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16175079625) (lf 8855301945472603127860) (lf 16175079625) (lf 16175079625)) (node (lf 7718199347) (lf 882810541734133802) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 3309923) (lf 93464394285092) (lf 10805715085)) (node (lf 134702591025331) (lf 9150485859658302554128) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626072694859) (lf 8855401031261475225664) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121131065) (lf 1099000917779185732) (lf 8121131065) (lf 8121131065))) (node (node (lf 1286173) (lf 810737553593761820) (lf 990883183661121574) (lf 1286173)) (node (lf 138001260109979) (lf 8265006121918684200988) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 74771018711048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 747672307484622856) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3408159) (lf 945832893064970252) (lf 1089541)) (node (lf 56628003266567) (lf 13087752250) (lf 909834881834975292) (lf 56628003266567)) (node (lf 48933166964805) (lf 1135024762163740712) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639371844329750628) (lf 93464864047140) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624500363) (lf 3342663) (lf 101159096746004) (lf 13624500363)) (node (lf 1974465) (lf 85771570872336) (lf 1974465) (lf 1974465)) (node (lf 14698602707) (lf 102266795671606) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867061) (lf 945860937054306354) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 3457393) (lf 1062950674377408548) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 9150666003643397701648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 7896134315027861192776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 1004423676739420234) (lf 8389615675) (lf 8389615675))) (node (node (lf 120957017759898) (lf 1116999920441557020) (lf 828755795830571050) (lf 120957017759898)) (node (lf 68723570810909) (lf 131951865233436) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 1004423672310235144) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 7231871349203642138632) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 8117396131735627300876) (lf 1006706695)) (node (lf 2751782949) (lf 1116998271643877440) (lf 1098993765584617532) (lf 2751782949)) (node (lf 58829979639883) (lf 102266258800686) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 115461539381284) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537246853) (lf 3293523) (lf 891820483057057812) (lf 10537246853)) (node (lf 102816485367955) (lf 1134986279256391696) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 105565599039546) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 101160975851576) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237127) (lf 3187075) (lf 1062958370958917668) (lf 1237127)) (node (lf 66524279136309) (lf 7084333436405832597532) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 136353267253326) (lf 16980386013) (lf 16980386013)) (node (lf 68727732084845) (lf 129755190755416) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319063) (lf 119857706909736) (lf 891810587452342322) (lf 1319063)) (node (lf 70922862567481) (lf 819754091852234792) (lf 70922862567481) (lf 70922862567481)) (node (lf 843847) (lf 1004411577950584844) (lf 843847) (lf 843847)) (node (lf 17248952545) (lf 7305712368694143107080) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 101158828146708) (lf 13355901063)) (node (lf 12550791339) (lf 15033983072) (lf 1098987168514900038) (lf 12550791339)) (node (lf 61028197556295) (lf 6863008549512073887796) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 1004400584578973734) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 3244381) (lf 801731996492808228) (lf 13892706439)) (node (lf 64325524299827) (lf 9150404794865009737744) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 109964048269376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 891820484734795844) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 734172510832263184) (lf 6789203551122010554406) (lf 1269787)) (node (lf 12953526453) (lf 7379517370382741323804) (lf 12953526453) (lf 12953526453)) (node (lf 53332555800609) (lf 138555109113976) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304224719069) (lf 630578720528236552) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830173) (lf 819754099167117364) (lf 9003074055346641010738) (lf 6509830173)) (node (lf 1630403) (lf 900822184887795752) (lf 1630403) (lf 1630403)) (node (lf 7583899689) (lf 105014769303572) (lf 7583899689) (lf 7583899689)) (node (lf 3408135) (lf 882780299661443080) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 76969840640012) (lf 1204357)) (node (lf 1466531) (lf 900827140072210486) (lf 909828285704781880) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 14362001448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 6376062996) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3522881) (lf 828755793682972692) (lf 2885787659)) (node (lf 11745452199) (lf 1080987068958376032) (lf 11745452199) (lf 11745452199)) (node (lf 131956429406408) (lf 8855337974269622157364) (lf 131956429406408) (lf 131956429406408)) (node (lf 16443662547) (lf 990885382885965866) (lf 16443662547) (lf 16443662547))) (node (node (lf 1319057) (lf 3228009) (lf 891810587452260388) (lf 1319057)) (node (lf 16376045746) (lf 136349106503696) (lf 16376045746) (lf 16376045746)) (node (lf 104576584825608357357895706) (lf 9150593972437638709312) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950812216) (lf 108858027212870) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129505521685) (lf 864780749122306076) (lf 7453367402570055188518) (lf 51129505521685)) (node (lf 1126004372998078618) (lf 109961632350236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 105012487553032) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 74770817515528) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 6789149493632830849036) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1080966176089964602) (lf 1062957271447273532) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1117015860944044072) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091627) (lf 101161445556260) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559941) (lf 3260747) (lf 101160975794196) (lf 15944059559941)) (node (lf 1466419) (lf 9297861653864642740240) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 8855301946572114755638) (lf 14698569875) (lf 14698569875)) (node (lf 13724936101522781798452) (lf 990896933328093234) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1243008891726479364) (lf 3424627) (lf 111055640952868) (lf 1243008891726479364)) (node (lf 101717107859607) (lf 864776894657396764) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 8855401035659521736776) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 115461539430482) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 98960543219752) (lf 1062942977796046890) (lf 270363)) (node (lf 11658900734477227950108) (lf 9150548916650155622428) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 827429) (lf 105012755857420) (lf 827429) (lf 827429)) (node (lf 8658034785) (lf 8117315064743311228936) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 891789696731414540) (lf 2617368583)) (node (lf 31338833158153) (lf 963880284506996808) (lf 1098999263142838332) (lf 31338833158153)) (node (lf 12175328519691862294538) (lf 9298023799943902789678) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 6376063012) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3178841) (lf 1098986069003108372) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 9150368766067990708240) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426915254343) (lf 9150449853951027707962) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549813) (lf 1098979471933562936) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 3416479) (lf 115454627168292) (lf 14429642899)) (node (lf 35737953542185) (lf 6715425576528734748700) (lf 35737953542185) (lf 35737953542185)) (node (lf 1135030266232520860) (lf 131955757547606) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 134155384815704) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269911) (lf 131952334995496) (lf 1098976173398392882) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 12080021544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 76972190007308) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 828737104132898824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541129293831) (lf 3211577) (lf 111055640756244) (lf 22541129293831)) (node (lf 15772115115) (lf 16644333688) (lf 1062970465587003480) (lf 15772115115)) (node (lf 13893198023) (lf 7084387492795500675124) (lf 13893198023) (lf 13893198023)) (node (lf 17248952557) (lf 1004410480183771174) (lf 17248952557) (lf 17248952557))) (node (node (lf 10035172900632860393480) (lf 3318163) (lf 891803990382395428) (lf 10035172900632860393480)) (node (lf 33538930286629) (lf 8264979093723850162192) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 8855337980866691924032) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 945863686705791044) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644179) (lf 878301992559493136) (lf 9002812839971183280166) (lf 3959644179)) (node (lf 1116998273120780468) (lf 7084387479601361141788) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12987084341976450695200) (lf 9150566962934502342742) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975724) (lf 765686706262409224) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319069) (lf 12080021539) (lf 945857082320977976) (lf 1319069)) (node (lf 1459221259681833026) (lf 1135009369000722472) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 13282160192310947151912) (lf 122607492284436) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3227913) (lf 7748524298456525225992) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 909801897425715208) (lf 90117)) (node (lf 1581217) (lf 963869282075574307) (lf 7305793459875714990136) (lf 1581217)) (node (lf 15369576645) (lf 1008911876090232872) (lf 15369576645) (lf 15369576645)) (node (lf 7449976939) (lf 107764957872148) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152083120300038) (lf 3522875) (lf 134148203511828) (lf 9740205152083120300038)) (node (lf 1941675) (lf 1080977171206242382) (lf 1941675) (lf 1941675)) (node (lf 16040714383) (lf 8855274923874838855732) (lf 16040714383) (lf 16040714383)) (node (lf 8255348851) (lf 122606687289382) (lf 8255348851) (lf 8255348851))) (node (node (lf 1224996691971768328) (lf 3490145) (lf 1062940778772611108) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 8043645186436697161744) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956297302) (lf 119859653066816) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577650871) (lf 122608700555332) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 963877532305375248) (lf 8707691956389057855526) (lf 14698127515)) (node (lf 32439015923739) (lf 8855274910680699322396) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 9150666047623862812768) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 891787497707831304) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1335431) (lf 3375389) (lf 1098955282677137420) (lf 1335431)) (node (lf 10773348921001831055364) (lf 981884785264377910) (lf 990893079266000952) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 16912449576) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 129749620613140) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3260741) (lf 828760191729549332) (lf 10403029131)) (node (lf 96218744414351) (lf 1135039058432458864) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 123157382692916) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 105015306321970) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 3244397) (lf 101159096746020) (lf 5570207763)) (node (lf 31339772698647) (lf 8855401004873196158992) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139083) (lf 113263120072776) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284664) (lf 1098987173548294214) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569869) (lf 963859940924637212) (lf 1062940778773020710) (lf 51131384569869)) (node (lf 68723839311931) (lf 8855337961075482624028) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 1004410478170505224) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 74772696563720) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 801717703512834060) (lf 4630683653)) (node (lf 819750800901554310) (lf 12885450816) (lf 990900775847247932) (lf 819750800901554310)) (node (lf 5973286921) (lf 7084360467899201519662) (lf 5973286921) (lf 5973286921)) (node (lf 16980517101) (lf 107758515421220) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206980094371930116) (lf 3457359) (lf 108856349261844) (lf 1206980094371930116)) (node (lf 92484965266054652776169490) (lf 900799095143464976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443482323) (lf 131953610063926) (lf 16443482323) (lf 16443482323)) (node (lf 16980549875) (lf 1099000916571226162) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 3309941) (lf 134148203708452) (lf 1237015)) (node (lf 9076653869361651925158) (lf 981870486713860124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861148) (lf 9150593976835685220424) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846315739) (lf 1062964968028889170) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 105564055535656) (lf 945849386142416938) (lf 221199)) (node (lf 516151) (lf 9150666010240467468316) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1004393985764278284) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 7305676339897124077576) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 7748515293456293724172) (lf 9597689991)) (node (lf 32438747488267) (lf 14362632278) (lf 909834882774548548) (lf 32438747488267)) (node (lf 129207314768011) (lf 113261375242286) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 129749620613156) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3342681) (lf 1098989367538040852) (lf 5301985295)) (node (lf 1482805) (lf 8264952072126085890064) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 131953878499386) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 111057050353724) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458889) (lf 3383707) (lf 1098999263142838308) (lf 12416458889)) (node (lf 11511308769138242388008) (lf 7896017197248293535772) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 778319) (lf 136354072559706) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 1099008059235991647) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564823) (lf 138549404860456) (lf 9002902918560800620594) (lf 1564823)) (node (lf 1153027620231119008) (lf 837769590141796392) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098343) (lf 1098955282677751820) (lf 8121098343) (lf 8121098343)) (node (lf 3252619) (lf 945830694041911304) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 90119) (lf 3440913) (lf 1098953083654438920) (lf 90119)) (node (lf 1335331) (lf 1008913530995081268) (lf 8117450199120411656248) (lf 1335331)) (node (lf 1630279) (lf 13422362664) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 122608834625556) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731907717) (lf 3326269) (lf 882796790993436692) (lf 9731907717)) (node (lf 25841409253391) (lf 1008923977362178134) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893181585) (lf 7600923348458071916596) (lf 13893181585) (lf 13893181585)) (node (lf 7986896947) (lf 1098969576328912934) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187983) (lf 3195235) (lf 93462515236900) (lf 1187983)) (node (lf 64324987297813) (lf 109960827043856) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 138551351017536) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147481) (lf 1062957271447494724) (lf 8121147481) (lf 8121147481))) (node (node (lf 14698111115) (lf 1116999919636250640) (lf 909818389160493094) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 105563585773596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 122606687084582) (lf 942183) (lf 942183)) (node (lf 1007711) (lf 990866690986377224) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1597579) (lf 3490077) (lf 76969840771084) (lf 1597579)) (node (lf 30239724216359) (lf 1116992774085738550) (lf 9003002001051137835064) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 1135020364117164072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 105014500835364) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624270987) (lf 3211591) (lf 945853783786012692) (lf 13624270987)) (node (lf 1974447) (lf 6641530507245635469328) (lf 1974447) (lf 1974447)) (node (lf 12470404365078690807826) (lf 8043744285419708792884) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867123) (lf 1004410480989077554) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 3285391) (lf 945857082320945188) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 9150566924451595370512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 131954818023496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 111063492919370) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 1008913529384468508) (lf 828755793951522858) (lf 121506840682637)) (node (lf 35738221977629) (lf 117658213859356) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990851) (lf 945830694914506760) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 6272640657369000624136) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 7305739392490930634764) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 111056580591676) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 8264952088618760306734) (lf 13490495625) (lf 13490495625)) (node (lf 7584211051) (lf 122608834625572) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720901) (lf 3195219) (lf 120952453562388) (lf 86321394720901)) (node (lf 102816619602099) (lf 981863889644093456) (lf 102816619602099) (lf 102816619602099)) (node (lf 16376365266) (lf 9150593966940080570422) (lf 16376365266) (lf 16376365266)) (node (lf 16980582645) (lf 882810542673657912) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838921751) (lf 3424633) (lf 1062957271447273508) (lf 5838921751)) (node (lf 1515577) (lf 1134992876326158364) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 119860592590926) (lf 16980353243) (lf 16980353243)) (node (lf 16846119099) (lf 120959097602136) (lf 16846119099) (lf 16846119099))) (node (node (lf 778255) (lf 113262784528424) (lf 828760193877082162) (lf 778255)) (node (lf 1564855) (lf 864786790262095912) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 882810539720867852) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 9002776794681489833992) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 91262015537172) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 15033172003) (lf 1062957271447437380) (lf 10994736874783047434250)) (node (lf 1053962173196812426) (lf 138550143057966) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 1004396186532397094) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3490139) (lf 134148203937812) (lf 11745222795)) (node (lf 64325255864371) (lf 8043600150440423374864) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 9298167921729048674362) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 120952655151164) (lf 7986896951) (lf 7986896951))) (node (node (lf 12349259912) (lf 3506559) (lf 7231889380094826070054) (lf 12349259912)) (node (lf 12953526455) (lf 9297969746852769595420) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 138553498501216) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 630578718649188360) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1318945) (lf 11678277678) (lf 990889780731117618) (lf 1318945)) (node (lf 614467) (lf 1116992771199516712) (lf 614467) (lf 614467)) (node (lf 7584129065) (lf 105014500835348) (lf 7584129065) (lf 7584129065)) (node (lf 3318163) (lf 1098953083654209544) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 747674506507747340) (lf 77978150488493595035746308)) (node (lf 417827) (lf 837769597188259894) (lf 891813887195267128) (lf 417827)) (node (lf 98530627489893313900199942) (lf 1117002666804314152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 115455096930324) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3440961) (lf 990883183660941332) (lf 1138699)) (node (lf 11142328850567594852390) (lf 1008926176385433690) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101141137) (lf 9298023803242437673012) (lf 15101141137) (lf 15101141137)) (node (lf 111830139851395719213236274) (lf 882798991828877354) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1187981) (lf 3342691) (lf 828760191729549348) (lf 1187981)) (node (lf 12349513906) (lf 117657408552976) (lf 12349513906) (lf 12349513906)) (node (lf 50033349713947) (lf 9150548936441364922432) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528305946681) (lf 909835982755938374) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15944730714125) (lf 878300893853155356) (lf 1062940778772791334) (lf 15944730714125)) (node (lf 138001260044443) (lf 8855301932278463594524) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 105012487421960) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 765686706262540296) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3473695) (lf 76971719819276) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 963877535123947578) (lf 945863679390810172) (lf 88859811120685952419553314)) (node (lf 4899528773) (lf 1008926169741606952) (lf 4899528773) (lf 4899528773)) (node (lf 1639378441600868458) (lf 105015306240036) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 882806686598234132) (lf 7453250302387237781643)) (node (lf 1974417) (lf 8043483056850111528976) (lf 1974417) (lf 1974417)) (node (lf 16309215443) (lf 8264979114614571089974) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 1004418177570586674) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 945853788618670227) (lf 3482023) (lf 1098979471933243428) (lf 945853788618670227)) (node (lf 101717107957927) (lf 810733698323644444) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 9150512912042392404040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 1062960569982378058) (lf 8255332443) (lf 8255332443))) (node (node (lf 990879889489084556) (lf 107214061027368) (lf 882798990016872490) (lf 990879889489084556)) (node (lf 11658630518499585720348) (lf 136349911810076) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 893029) (lf 1062924286098661384) (lf 893029) (lf 893029)) (node (lf 8658067553) (lf 7305658325498614562824) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543577607) (lf 3260715) (lf 8707691942095406694412) (lf 1543577607)) (node (lf 31338833174537) (lf 13423108168) (lf 120952453791804) (lf 31338833174537)) (node (lf 12175328519692063694914) (lf 7600896323561772761134) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 115455096930340) (lf 7449927727) (lf 7449927727))) (node (node (lf 702640716170477700) (lf 3342675) (lf 945863679390810132) (lf 702640716170477700)) (node (lf 133603213615283) (lf 6641611572038928285712) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 7600923351756606799930) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114357) (lf 105015709204536) (lf 16712114357) (lf 16712114357))) (node (node (lf 1499287) (lf 3219847) (lf 1098987168514752548) (lf 1499287)) (node (lf 35737953558569) (lf 95667980976156) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 138552290541646) (lf 15101304989) (lf 15101304989)) (node (lf 68727732019293) (lf 129749620613208) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319055) (lf 119859854393384) (lf 97862440943666) (lf 1319055)) (node (lf 70922862567457) (lf 837768490630152232) (lf 70922862567457) (lf 70922862567457)) (node (lf 843815) (lf 909804096918732812) (lf 843815) (lf 843815)) (node (lf 17248952513) (lf 801715506368626696) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 4026826772) (lf 13356032135)) (node (lf 11745452171) (lf 16107462768) (lf 9003002008747719229510) (lf 11745452171)) (node (lf 43435743043599) (lf 7084369478396991160372) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194349) (lf 1004403883113906214) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892968591) (lf 3277149) (lf 828753594659684388) (lf 13892968591)) (node (lf 29140480991253) (lf 7084387473004291375120) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 7896107289032050409536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 1004411581708681284) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 89619861667856) (lf 801731997163995174) (lf 1946378259)) (node (lf 136902151184565) (lf 100066027552796) (lf 136902151184565) (lf 136902151184565)) (node (lf 12987084341976450695256) (lf 8265105228598277226574) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224653533) (lf 8117197971152999383048) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362346513) (lf 837768497676632116) (lf 882806686598266936) (lf 4362346513)) (node (lf 1663171) (lf 12482723880) (lf 1663171) (lf 1663171)) (node (lf 8120770601) (lf 122606955347988) (lf 8120770601) (lf 8120770601)) (node (lf 3457287) (lf 8707745983091911983112) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 882782497342128140) (lf 1335429)) (node (lf 29139809902597) (lf 12215148598) (lf 9002920936257845018680) (lf 29139809902597)) (node (lf 118211393167559) (lf 14630469672) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 14965997588) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3547567) (lf 93462515236884) (lf 5033271307)) (node (lf 11745452175) (lf 1117015865977405536) (lf 11745452175) (lf 11745452175)) (node (lf 123159128375440) (lf 9298059832039456702516) (lf 123159128375440) (lf 123159128375440)) (node (lf 16443662515) (lf 1004423674591936554) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 3260777) (lf 945853783786012708) (lf 1204243)) (node (lf 16376070325) (lf 138548129792016) (lf 16376070325) (lf 16376070325)) (node (lf 104576584825607806998102042) (lf 9298167925027583557696) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905775554745) (lf 122608834773062) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 33537319477261) (lf 900827138327379996) (lf 882796792335859750) (lf 33537319477261)) (node (lf 1126004372998013082) (lf 7600959364060951412764) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 1004393985495842824) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 882780298319003656) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 747674507984289804) (lf 1409392645)) (node (lf 100617059360903) (lf 1116994973108994106) (lf 1098986069003108412) (lf 100617059360903)) (node (lf 4899528713) (lf 1135030259721961512) (lf 4899528713) (lf 4899528713)) (node (lf 16175177963) (lf 12818284580) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 3293515) (lf 990893079265738772) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 810727101253877776) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309182611) (lf 9150449851752004452406) (lf 16309182611) (lf 16309182611)) (node (lf 13724936103172250566708) (lf 1004423675128807474) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1243022086335799314) (lf 3178869) (lf 115454224334884) (lf 1243022086335799314)) (node (lf 135802102669479) (lf 900805692213231644) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 9150548940839411433544) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 115455096979538) (lf 16980599027) (lf 16980599027))) (node (node (lf 270359) (lf 100059182333987) (lf 7305793452179133595690) (lf 270359)) (node (lf 11658900736126696718364) (lf 9150566931048665137180) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7852630117) (lf 76972189450252) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 8707610875103090622472) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3440943) (lf 945832893065166860) (lf 4764852231)) (node (lf 3825541157) (lf 1008916280780783688) (lf 1099008059235991612) (lf 3825541157)) (node (lf 99740291233317385788735498) (lf 109962840309806) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 14965997604) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3211609) (lf 108857557303316) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 7084360451406527102992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106488855) (lf 9298023806540972556346) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 107764957872188) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159239) (lf 3441021) (lf 1062964968028782628) (lf 12282159239)) (node (lf 66524816023605) (lf 6862999529118679597084) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826911) (lf 136353804124246) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 1062970465587028060) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269903) (lf 131954482479144) (lf 7305793456577180106802) (lf 1269903)) (node (lf 11806492703664705601568) (lf 963869282075574312) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 990868890211549196) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 9002839845076273135624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541129293829) (lf 3277113) (lf 115454224138260) (lf 22541129293829)) (node (lf 15771984011) (lf 16644595832) (lf 1098999263142838360) (lf 15771984011)) (node (lf 16040714443) (lf 7379535397975390371892) (lf 16040714443) (lf 16040714443)) (node (lf 1974509) (lf 1004411579695415334) (lf 1974509) (lf 1974509))) (node (node (lf 10035172900632860393480) (lf 3375457) (lf 909818389160312868) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 9297996761853464100880) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882121) (lf 9150485886046581620800) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 945863680263340100) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 837759150552727568) (lf 828753594928267302) (lf 6107389979)) (node (lf 1531963) (lf 7379535384781250838556) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450662432) (lf 8855446079352376918102) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609606975708) (lf 801715503818244104) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805813393) (lf 12080930868) (lf 101160975827000) (lf 10805813393)) (node (lf 1459205866317692932) (lf 900825483422728232) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 13282196221107966115880) (lf 101161445556244) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3293449) (lf 891787498916200456) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 8707773004689676255240) (lf 155653)) (node (lf 1843361) (lf 963869282075697204) (lf 7453367412465659838520) (lf 1843361)) (node (lf 13490495621) (lf 1080969471201902632) (lf 13490495621) (lf 13490495621)) (node (lf 8255283307) (lf 107758515421204) (lf 8255283307) (lf 8255283307))) (node (node (lf 9740205152083120300036) (lf 3178813) (lf 801731996492808212) (lf 9740205152083120300036)) (node (lf 1941645) (lf 1135020368882270286) (lf 1941645) (lf 1941645)) (node (lf 8781650092016033906830) (lf 9297996781644673400884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 1004423674323501094) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956877) (lf 3514795) (lf 1098969576328445988) (lf 9731956877)) (node (lf 33538661720085) (lf 8265006115321614434320) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549304248486510664) (lf 123158187999296) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 9150697582724241866934) (lf 990899676537126980) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 981891930814890000) (lf 9002839861568947552294) (lf 12550627475)) (node (lf 67623924949035) (lf 9150422815860589019164) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 9298240000213807661152) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 909801896485748744) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597575) (lf 3391773) (lf 747674506507878412) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1008906383028650038) (lf 1062950674377670712) (lf 88255274414891845003001860)) (node (lf 8486466157489772093634) (lf 963883575726948392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 129757338238996) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3293509) (lf 97860561813524) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1135043456478969976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 131953475846196) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 122607492366386) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570256915) (lf 3260781) (lf 882806686598234148) (lf 5570256915)) (node (lf 65424767508519) (lf 9150548910053085855760) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733373595) (lf 117661166649416) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905708437688) (lf 1098987168514957382) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85837127663781805736280084) (lf 963877533110681628) (lf 9003001991155533185062) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 9150485866255372320796) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 891787499385962504) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 990866690986508296) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 9002812825677532119052) (lf 4630814725)) (node (lf 1035927981531652258) (lf 13087801408) (lf 1062958370958917692) (lf 1035927981531652258)) (node (lf 13490512069) (lf 7379508373079091216430) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 122608700391460) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720907) (lf 3490127) (lf 111055640952852) (lf 86321394720907)) (node (lf 92487031319406406334308386) (lf 9664004112) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443400389) (lf 136351656640566) (lf 16443400389) (lf 16443400389)) (node (lf 139104664576181) (lf 101159298105400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691175955) (lf 3342709) (lf 891820483057057828) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 1008892084880736284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 9150666034429723279432) (lf 15101305051) (lf 15101305051)) (node (lf 16846315707) (lf 1098993770618060882) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 109964249595944) (lf 1062942977796276266) (lf 778267)) (node (lf 516143) (lf 9298239962830412316700) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 765688908842614796) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 7748398197666958622728) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134560903) (lf 3227955) (lf 882782498684698636) (lf 10134560903)) (node (lf 58827831894059) (lf 14362894422) (lf 8707773037675025088580) (lf 58827831894059)) (node (lf 1053962173398212802) (lf 123156980039726) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 134153237332004) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3359067) (lf 115454627168276) (lf 9731956875)) (node (lf 33538930286643) (lf 8855247882485865283600) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038389123694614) (lf 136351925076026) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 115455096930364) (lf 8121147479) (lf 8121147479))) (node (node (lf 101165808402568) (lf 3408255) (lf 1099008059235991588) (lf 101165808402568)) (node (lf 106115288719541) (lf 8043591149838238384156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843423) (lf 138553095848026) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 630578715964833800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 138546787147816) (lf 9002920932959310135346) (lf 1826967)) (node (lf 1597507) (lf 864791188308672552) (lf 1597507) (lf 1597507)) (node (lf 7584145481) (lf 12818087956) (lf 7584145481) (lf 7584145481)) (node (lf 3260675) (lf 74772696760328) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155655) (lf 3457297) (lf 8707854069482969071624) (lf 155655)) (node (lf 303139) (lf 1080962877555081268) (lf 8707746009480191049784) (lf 303139)) (node (lf 47834058006599) (lf 927851479636181032) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960491) (lf 111057050353684) (lf 7449960491) (lf 7449960491))) (node (node (lf 13490004101) (lf 3350935) (lf 891803990382395412) (lf 13490004101)) (node (lf 61026049810471) (lf 1117010368419266646) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079631) (lf 7896071253637961613364) (lf 16175079631) (lf 16175079631)) (node (lf 8255332435) (lf 1099000915765919782) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940489) (lf 3228003) (lf 882798990016725028) (lf 9731940489)) (node (lf 93091568025198314593337380) (lf 8043681215233716191248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 67626206978123) (lf 9298086860234290741312) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034805) (lf 1098986074036666436) (lf 8658034805) (lf 8658034805))) (node (node (lf 14698373275) (lf 1135014318145765392) (lf 945847186716327974) (lf 14698373275)) (node (lf 102816351084699) (lf 7600923335263932383260) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 107764958093380) (lf 942187) (lf 942187)) (node (lf 909375) (lf 1062924286098046984) (lf 909375) (lf 909375)))) (node (node (node (lf 1597587) (lf 3522845) (lf 882782497342259212) (lf 1597587)) (node (lf 30239724199943) (lf 864793393975787578) (lf 9003074058645175894072) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 1008923970718318632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 122606686879780) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476885643) (lf 3260743) (lf 97862440861716) (lf 11476885643)) (node (lf 16174817455) (lf 6862891436130552741904) (lf 16174817455) (lf 16174817455)) (node (lf 12470512451469747699730) (lf 9298167918430513791028) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329415221) (lf 1004411580500721714) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013756563) (lf 3375473) (lf 101160975794212) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 8855446040869469945872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 136352864600136) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 111057050468426) (lf 8389615731) (lf 8389615731))) (node (node (lf 87971467575436) (lf 1080953531236483100) (lf 7231952432688632627242) (lf 87971467575436)) (node (lf 68723839311925) (lf 119857237147676) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990819) (lf 74773166751752) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 6789149491433807593480) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 107761535877253) (lf 3162411) (lf 7748461250260765179916) (lf 107761535877253)) (node (lf 31338833174565) (lf 1080969474624847936) (lf 115454627168316) (lf 31338833174565)) (node (lf 110514207752328) (lf 9297969756748374245422) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211023) (lf 111063492804644) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940485) (lf 3227987) (lf 129749620326420) (lf 9731940485)) (node (lf 100617462112403) (lf 1008885487810969616) (lf 100617462112403) (lf 100617462112403)) (node (lf 16376283332) (lf 9298276005921082507318) (lf 16376283332) (lf 16376283332)) (node (lf 139104933028021) (lf 882806688410271800) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10256777044238822162438) (lf 3449251) (lf 1098986069003108388) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 6641611578635998052380) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 123159127523406) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 120952655151192) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664369572614215221262) (lf 117658683621416) (lf 9002839868166017318962) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 11677319208) (lf 1564847) (lf 1564847)) (node (lf 134156258156740) (lf 882782499154460684) (lf 134156258156740) (lf 134156258156740)) (node (lf 17249018081) (lf 801715504489578504) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355835527) (lf 3375413) (lf 93461307228180) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 15033720928) (lf 1098986069003272260) (lf 10994736881380117200906)) (node (lf 8634058124478159274122) (lf 8265069182209072152622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211053) (lf 860285396503117862) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892706443) (lf 3539291) (lf 1099008059235991572) (lf 13892706443)) (node (lf 33538661834789) (lf 8264961079325340647440) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951430) (lf 9298239979323086733370) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798679) (lf 134148203995196) (lf 7986798679) (lf 7986798679))) (node (node (lf 101165808402568) (lf 3539327) (lf 7453250308979743342630) (lf 101165808402568)) (node (lf 136902151184567) (lf 6863008536317934354460) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 136355548954736) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 7231754255613330292744) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830097) (lf 13087653934) (lf 1098976173398622258) (lf 2214830097)) (node (lf 680003) (lf 1135007169977434152) (lf 680003) (lf 680003)) (node (lf 8121098313) (lf 91265840758804) (lf 8121098313) (lf 8121098313)) (node (lf 3326211) (lf 7305793433487435923464) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 801717702841499660) (lf 1106053)) (node (lf 1368227) (lf 864791194952532022) (lf 8707755016679445807160) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 1135017065582231592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 122609640030228) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3473729) (lf 1062940778772611092) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 1117012567442522202) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174882961) (lf 109963242962996) (lf 16174882961) (lf 16174882961)) (node (lf 16577896691) (lf 1004411579963850794) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715081) (lf 3178857) (lf 97860561813540) (lf 10805715081)) (node (lf 134152768102578) (lf 123154966773776) (lf 134152768102578) (lf 134152768102578)) (node (lf 104575551798932480008470554) (lf 9150566950839874437184) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658034777) (lf 945864779774967878) (lf 8658034777) (lf 8658034777))) (node (node (lf 51129237069845) (lf 819744752848519196) (lf 1098969576328626214) (lf 51129237069845)) (node (lf 855786745484361882) (lf 9150449837458353291292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 74773166194696) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 801715503818375176) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 6272640659568023879692) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1008908582051905594) (lf 107758045659196) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 1135026961187029032) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441399517284) (lf 122607492284452) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155085) (lf 3195211) (lf 891813885987192852) (lf 1155085)) (node (lf 16174817425) (lf 8264843985735028801552) (lf 16174817425) (lf 16174817425)) (node (lf 14430134419) (lf 105565330604086) (lf 14430134419) (lf 14430134419)) (node (lf 13724936103172250681396) (lf 105015306551346) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 29139004465171) (lf 3506545) (lf 107756703416356) (lf 29139004465171)) (node (lf 101717107957911) (lf 819740897712603164) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 8043744296414825070664) (lf 1810525) (lf 1810525)) (node (lf 8255332411) (lf 1098989372571549770) (lf 8255332411) (lf 8255332411))) (node (node (lf 120956816408716) (lf 98959536488483) (lf 909820588183748650) (lf 120956816408716)) (node (lf 11658900736126696767540) (lf 138548935098396) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 958565) (lf 1098983321566609416) (lf 958565) (lf 958565)) (node (lf 8658067521) (lf 7453232278088559411208) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 9002839847275296391180) (lf 2617319431)) (node (lf 3825541159) (lf 13423370312) (lf 129749620555836) (lf 3825541159)) (node (lf 12175256455500754599946) (lf 7379562416274619760686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 122609640030244) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3424599) (lf 107758045659156) (lf 1171471)) (node (lf 102816619585683) (lf 8043564121643404345360) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426915254355) (lf 8265006138411358617658) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980549861) (lf 122607895248952) (lf 16980549861) (lf 16980549861))) (node (node (lf 1761431) (lf 3375485) (lf 111056580591652) (lf 1761431)) (node (lf 66524816023607) (lf 7600842270470639566876) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218653) (lf 119861129461846) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558125) (lf 134153237332056) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564833) (lf 123156241842216) (lf 990889780730888242) (lf 1564833)) (node (lf 11806208975238779568160) (lf 864790088797028392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 945832893937762316) (lf 6912794663) (lf 6912794663)) (node (lf 17248821441) (lf 9002812823478508863496) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 107756703219732) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 16107724912) (lf 1062960569982320714) (lf 15772016811)) (node (lf 12322920488879339945998) (lf 100067638165556) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974511) (lf 122606687060006) (lf 1974511) (lf 1974511))) (node (node (lf 7600842263877932630150) (lf 3293533) (lf 91263491948580) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 102264245534736) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 8043681241621995257920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 909834889686761540) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 107212047712272) (lf 7231925408891845099558) (lf 3959660571)) (node (lf 16711622837) (lf 8264961085922410414108) (lf 16711622837) (lf 16711622837)) (node (lf 12986944728738600517664) (lf 8265123242996786741326) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139104664527069) (lf 74769206771720) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509830161) (lf 864790095440904244) (lf 891813885987225656) (lf 6509830161)) (node (lf 1728707) (lf 1008908577555300392) (lf 1728707) (lf 1728707)) (node (lf 13282196226605658701896) (lf 105015306240020) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3178761) (lf 9002893888271801679880) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 891789696731086860) (lf 1597573)) (node (lf 55528894308389) (lf 13087719478) (lf 945857082723811384) (lf 55528894308389)) (node (lf 127007486189767) (lf 15033172008) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 120952655151124) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3178821) (lf 945849385739436052) (lf 2885804043)) (node (lf 16040452267) (lf 1135030264486920288) (lf 16040452267) (lf 16040452267)) (node (lf 131955221397648) (lf 113261777895476) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880275) (lf 1098983323848310826) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 3309929) (lf 97862440861732) (lf 1543675923)) (node (lf 1499191) (lf 8043708236831480463376) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 9150666030031676768320) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 990900776048754758) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537050976269) (lf 10940022812) (lf 8707745999584586399782) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 7896107269240841109532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 74771019038728) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 891787497707962376) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 7231871351402665394188) (lf 2483134469)) (node (lf 127005875364007) (lf 900827140743299136) (lf 909835981346619452) (lf 127005875364007)) (node (lf 5973286981) (lf 1117024657037197352) (lf 5973286981) (lf 5973286981)) (node (lf 16980484331) (lf 6375833636) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206973497100812292) (lf 3342667) (lf 1062950674377408532) (lf 1206973497100812292)) (node (lf 63225878454323) (lf 819734300642836496) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605361344659) (lf 109963377180726) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028083) (lf 1098976173398417458) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243022085866012676) (lf 3195253) (lf 5906071588) (lf 1243022085866012676)) (node (lf 100617327796375) (lf 10469310492) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 8265123239698251857992) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 122609640079442) (lf 16980599019) (lf 16980599019))) (node (node (lf 270351) (lf 100066497314856) (lf 7453367404769078444074) (lf 270351)) (node (lf 1564735) (lf 8855446047466539712540) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 122604941901836) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 9002758780282980319240) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 76971720015884) (lf 4764917767)) (node (lf 2751766537) (lf 1080973872671359048) (lf 891820484265033796) (lf 2751766537)) (node (lf 129207314800843) (lf 7600959373956556062766) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 120952655151140) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723147) (lf 3227993) (lf 1098987168514752532) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 98965710602256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 109963645616186) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298276040563618513076) (lf 107758515421244) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642887) (lf 3506557) (lf 120952453791780) (lf 14429642887)) (node (lf 66524279119913) (lf 7084360458003596869660) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 138552827412566) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 1098999263142862940) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564827) (lf 136350381572136) (lf 882803389405626418) (lf 1564827)) (node (lf 11806492703664705568800) (lf 1008905279020367912) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 1004423672578670604) (lf 16577781927) (lf 16577781927)) (node (lf 3195139) (lf 882780298319200264) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926016521) (lf 3359035) (lf 5905874964) (lf 40134926016521)) (node (lf 102816082649227) (lf 16912769148) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893197967) (lf 102266661453876) (lf 13893197967) (lf 13893197967)) (node (lf 2105585) (lf 1004413778718703654) (lf 2105585) (lf 2105585))) (node (node (lf 1224988445433233416) (lf 3408225) (lf 945847186716147748) (lf 1224988445433233416)) (node (lf 64325524332597) (lf 7379562399781945344016) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526963769417) (lf 9298059838636526469184) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880247) (lf 1004418178778546244) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 864780748316999696) (lf 7231952430489609371686) (lf 10537361555)) (node (lf 33539064487979) (lf 102265050841116) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821469) (lf 9150666042126304673878) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609606910172) (lf 828737101985120264) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12953329821) (lf 12080144436) (lf 990893079265771576) (lf 12953329821)) (node (lf 11953940559313576148996) (lf 12885426216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605658472488) (lf 122607894986772) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3326217) (lf 8117459179931387346952) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 990866690986934280) (lf 286725)) (node (lf 15100813457) (lf 963877534721294388) (lf 7748515317645549535288) (lf 15100813457)) (node (lf 15369543813) (lf 1116998268757737512) (lf 15369543813) (lf 15369543813)) (node (lf 7315742795) (lf 122608700391444) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731907719) (lf 3244349) (lf 828753594659684372) (lf 9731907719)) (node (lf 15839084684) (lf 981902377450422358) (lf 15839084684) (lf 15839084684)) (node (lf 15101190345) (lf 7379562419573154644020) (lf 15101190345) (lf 15101190345)) (node (lf 7852679219) (lf 1062972118746890278) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956873) (lf 3539297) (lf 801734195516096548) (lf 9731956873)) (node (lf 64325524299813) (lf 9150449830861283524624) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549304248956297288) (lf 131954281152576) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2039929) (lf 1004423676336767044) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 1008913528579162128) (lf 882796790993616934) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 9297996768450533867548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942181) (lf 9298276029010826690656) (lf 942181) (lf 942181)) (node (lf 1056863) (lf 945830694041583624) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3440925) (lf 801717702841630732) (lf 1204363)) (node (lf 10773348927598900822020) (lf 1008913531129298998) (lf 1098979471933505592) (lf 10773348927598900822020)) (node (lf 7896134315035445444742) (lf 981897974504865832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234301610) (lf 134153237331988) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3342661) (lf 882803388063301652) (lf 13624254603)) (node (lf 1581231) (lf 1135043458626453624) (lf 1581231) (lf 1581231)) (node (lf 63228026183699) (lf 136351522422836) (lf 63228026183699) (lf 63228026183699)) (node (lf 9224480056519836713138) (lf 882810542271004722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 3309933) (lf 891813885987192868) (lf 5570453523)) (node (lf 65424633258023) (lf 8265123208911926280208) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 119860189937736) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754200477880) (lf 1099000917913403462) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85837127663781805736280076) (lf 981874339434151964) (lf 801734196187250730) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 9298059818845317169180) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 1004411577682149384) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 1062924286098178056) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 828739301277106188) (lf 9463472261)) (node (lf 1035923583015338118) (lf 963875884313002048) (lf 1098987168514752572) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 7600869301964008489006) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399416036) (lf 108864469516324) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940491) (lf 3539279) (lf 115454224334868) (lf 9731940491)) (node (lf 92487031301390908245950482) (lf 927820693310341136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482309) (lf 138550679928886) (lf 16443482309) (lf 16443482309)) (node (lf 16443662517) (lf 105015708975160) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691175943) (lf 3252619) (lf 909834881834975268) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 1080949679992406044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 9298276015816687157320) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250203) (lf 1098993765584724050) (lf 16846250203) (lf 16846250203))) (node (node (lf 188431) (lf 1335336) (lf 1098971775352111146) (lf 188431)) (node (lf 1581247) (lf 9298275991627431346204) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 1004400582834143244) (lf 16443613413) (lf 16443613413)) (node (lf 17249050849) (lf 765686709349597192) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208302727) (lf 3277107) (lf 891789697939456012) (lf 11208302727)) (node (lf 10994520702000933650442) (lf 14631067738) (lf 945863679793578052) (lf 10994520702000933650442)) (node (lf 981897982089117834) (lf 131953073193006) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 134148203995172) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 3391835) (lf 1098993765584617492) (lf 11745239183)) (node (lf 31339638579237) (lf 9297969740255699828752) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 138550948364346) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 12818513980) (lf 8121147447) (lf 8121147447))) (node (node (lf 10738647176) (lf 3441023) (lf 6567806593440074252326) (lf 10738647176)) (node (lf 12416639157) (lf 8264952078723155656732) (lf 12416639157) (lf 12416639157)) (node (lf 1827035) (lf 131956428636256) (lf 1827035) (lf 1827035)) (node (lf 114852675792886373586534460) (lf 630578717038575624) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564815) (lf 138551552344104) (lf 945853784188928050) (lf 1564815)) (node (lf 565315) (lf 900819985864507432) (lf 565315) (lf 565315)) (node (lf 7584145449) (lf 6375637012) (lf 7584145449) (lf 7584145449)) (node (lf 3285391) (lf 990866690986704904) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286727) (lf 3490065) (lf 9003001974662858768392) (lf 286727)) (node (lf 319523) (lf 1135006070465912884) (lf 9002893914660080746552) (lf 319523)) (node (lf 56630687883271) (lf 981894675969933352) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255266891) (lf 122609103093780) (lf 8255266891) (lf 8255266891))) (node (node (lf 13490069641) (lf 3375425) (lf 909818389160312852) (lf 13490069641)) (node (lf 61026049810447) (lf 1135024766928781398) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101190289) (lf 8265006135112823734324) (lf 15101190289) (lf 15101190289)) (node (lf 8255332403) (lf 93464864194602) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940489) (lf 3260771) (lf 909820588183601188) (lf 9731940489)) (node (lf 93091568025198314593337364) (lf 8265042144118633463824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398212635) (lf 8265105220901695832128) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121131097) (lf 1098986069003329604) (lf 8121131097) (lf 8121131097))) (node (node (lf 8043618171440365453450) (lf 89620666974236) (lf 91265371176998) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 7896071240443822080028) (lf 138001260109995) (lf 138001260109995)) (node (lf 942115) (lf 630578720997998600) (lf 942115) (lf 942115)) (node (lf 115457138689183988937637950) (lf 1098953083653881864) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 891789696731217932) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 12483584058) (lf 891820483057057852) (lf 56628540203047)) (node (lf 1646665) (lf 1117010363385823272) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408036) (lf 105014769303588) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3293511) (lf 1098976173398310932) (lf 13624369291)) (node (lf 1581201) (lf 7084252365015470014480) (lf 1581201) (lf 1581201)) (node (lf 12470512453668770955282) (lf 9298239976024551850036) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867109) (lf 1004413779524010034) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 3408241) (lf 990893079265738788) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 9298167898639304491024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 138551887888456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 990902975072010314) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489084556) (lf 1116982328255512604) (lf 7453313361573549899818) (lf 990879889489084556)) (node (lf 68723839311901) (lf 123155772080156) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 990866691188293640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 747672308961034248) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3195179) (lf 828739303156154380) (lf 1105927)) (node (lf 22542605918217) (lf 1080971125838446656) (lf 1062964968028782652) (lf 22542605918217)) (node (lf 1663051) (lf 9150404811357684154414) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 111057050353700) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279629) (lf 3277139) (lf 134148203708436) (lf 10537279629)) (node (lf 133602945179827) (lf 1116971880478474256) (lf 133602945179827) (lf 133602945179827)) (node (lf 16376365252) (lf 7379562422871689527354) (lf 16376365252) (lf 16376365252)) (node (lf 16712114405) (lf 1004411580903374904) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237139) (lf 3539321) (lf 108857557303332) (lf 1237139)) (node (lf 31339772813353) (lf 6862972507520915324956) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766813) (lf 131955220676686) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 122610311200856) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 117660831105064) (lf 882803388063383602) (lf 1319067)) (node (lf 1581121) (lf 927837185984806952) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 891789698409218060) (lf 1892455) (lf 1892455)) (node (lf 17249018049) (lf 7231925392399170682888) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 97859890610196) (lf 11208417415)) (node (lf 90068884532267569981440010) (lf 15033172035) (lf 8707854102468317904964) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 9150593962542034059310) (lf 1695823) (lf 1695823)) (node (lf 8657969261) (lf 801731999512805414) (lf 8657969261) (lf 8657969261))) (node (node (lf 11745222791) (lf 3178845) (lf 765703198936973348) (lf 11745222791)) (node (lf 33538661834773) (lf 8855256889685120040976) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 9298276008120105762874) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 134155384815676) (lf 7986798647) (lf 7986798647))) (node (node (lf 12349341832) (lf 1335363) (lf 8117333095634495160358) (lf 12349341832)) (node (lf 16711622839) (lf 7084369465202851627036) (lf 16711622839) (lf 16711622839)) (node (lf 70925010313305) (lf 138554572243056) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304224719085) (lf 7305541231908302716936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346525) (lf 1008913530592428078) (lf 9003001997752602951730) (lf 4362346525)) (node (lf 1614019) (lf 864793387331960872) (lf 1614019) (lf 1614019)) (node (lf 8121098281) (lf 122606686879764) (lf 8121098281) (lf 8121098281)) (node (lf 3350935) (lf 7453367386077380771848) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 828739301008375820) (lf 1138821)) (node (lf 1400995) (lf 900819991971561526) (lf 9002902921859335503928) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 13825065000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 12818513940) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812045835) (lf 3506497) (lf 1098969576328445972) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 1080987066810892384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079569) (lf 8265042163909842763828) (lf 16175079569) (lf 16175079569)) (node (lf 16846332147) (lf 105014769680426) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187977) (lf 3211625) (lf 882803388063301668) (lf 1187977)) (node (lf 134152768102578) (lf 131951059927056) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357961242) (lf 8855446067257749012544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8120901689) (lf 1004418178912763974) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143888187405) (lf 837759151358033948) (lf 7305793449980110340134) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 9298023790048298139676) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 122604673466376) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 828737101985251336) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 6567788564747913576460) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1008913531397734458) (lf 990899676335603772) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 1080987063388209192) (lf 5973286983) (lf 5973286983)) (node (lf 1639378441600868452) (lf 105015708942372) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 15944059559947) (lf 3244363) (lf 945857082320945172) (lf 15944059559947)) (node (lf 131954281660560) (lf 8855139796094808195088) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309248211) (lf 8265006136212335362102) (lf 16309248211) (lf 16309248211)) (node (lf 13724918087124272316468) (lf 122607492595762) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836931262867980292) (lf 3539313) (lf 108856349261860) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 837755296490520604) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 8265105225299742343240) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255266907) (lf 1098989367538212938) (lf 8255266907) (lf 8255266907))) (node (node (lf 120957017759884) (lf 98966985670696) (lf 93464394432554) (lf 120957017759884)) (node (lf 11658900736126696767516) (lf 8855401011470265925660) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 827461) (lf 1098953083654496264) (lf 827461) (lf 827461)) (node (lf 8658034801) (lf 747672310840082440) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 882782497342455820) (lf 4764803079)) (node (lf 2751782921) (lf 963880277192015907) (lf 134148203937852) (lf 2751782921)) (node (lf 12175328513094792527882) (lf 105564793733166) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 12818513956) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3539287) (lf 1062957271447273492) (lf 1140973575)) (node (lf 133603213598867) (lf 8855220860888101011472) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587159) (lf 8855301948771138011194) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664461493) (lf 990893079265796152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159251) (lf 3391869) (lf 1098989367538040868) (lf 12282159251)) (node (lf 66524279136297) (lf 8264925057125391384604) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353181) (lf 123159664394326) (lf 16980353181) (lf 16980353181)) (node (lf 70926889558077) (lf 134148203995224) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1826977) (lf 123158389325864) (lf 1062947375842558002) (lf 1826977)) (node (lf 11806492703664705601592) (lf 900818886352863272) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 105012756414476) (lf 16040911047) (lf 16040911047)) (node (lf 9482761497348356702400) (lf 828737102253850632) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1122313) (lf 3522871) (lf 108856349065236) (lf 1122313)) (node (lf 12550758539) (lf 16643981347) (lf 9003074068540780544074) (lf 12550758539)) (node (lf 12322920488879339913230) (lf 9297978767246163886132) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952557) (lf 882796792805621798) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187857) (lf 3342685) (lf 882796790993436708) (lf 1187857)) (node (lf 64324987412501) (lf 8043618164838932889616) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 8265042170506912530496) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 909834883244310596) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 878300893047848976) (lf 7453286337776762372134) (lf 6107144219)) (node (lf 16711688377) (lf 9150404801462079504412) (lf 16711688377) (lf 16711688377)) (node (lf 106390194929471084095537184) (lf 8265123247394833252438) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131228) (lf 747672307484491784) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092321) (lf 900827139937992756) (lf 909828284765143096) (lf 6510092321)) (node (lf 1613893) (lf 1080966172666970152) (lf 1613893) (lf 1613893)) (node (lf 13282196226605658701864) (lf 97862910623764) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3211529) (lf 7453376393276635529224) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 945832893064839180) (lf 1138823)) (node (lf 10773132748219717271556) (lf 927848737836482614) (lf 8707809059874974351416) (lf 10773132748219717271556)) (node (lf 113812943986823) (lf 16107044904) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 122610311200788) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3195205) (lf 93464394285076) (lf 5033517067)) (node (lf 11745419407) (lf 1117024659922944112) (lf 11745419407) (lf 11745419407)) (node (lf 131956429406352) (lf 117659824472116) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880243) (lf 1098971775352168490) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 3342697) (lf 990889780730806308) (lf 1812111379)) (node (lf 31339772796967) (lf 8043744265628499492880) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 9298239982621621616704) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754200477940) (lf 1004423676470984774) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 51129237020685) (lf 13087506460) (lf 9002893904764476096550) (lf 51129237020685)) (node (lf 35738222026805) (lf 8043681221830785957916) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 105012487749640) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 909801896485879816) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 7453232280287582666764) (lf 4630618117)) (node (lf 127005338427527) (lf 12885426211) (lf 945864778902454332) (lf 127005338427527)) (node (lf 48933166948361) (lf 1135043453861691432) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091621) (lf 14965768228) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206980094371930122) (lf 3359055) (lf 1098979471933243412) (lf 1206980094371930122)) (node (lf 32439284424723) (lf 837748699420753936) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 9150485880549023481910) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 1098983324385181746) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931262867980292) (lf 3228021) (lf 120952453562404) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 927827290380107804) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846489067610) (lf 9150566955237920948296) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599003) (lf 990907373118521426) (lf 16980599003) (lf 16980599003))) (node (node (lf 778273) (lf 102265520603176) (lf 882798991359115306) (lf 778273)) (node (lf 532543) (lf 9150593952646429409308) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 105012755988492) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 765686707470549000) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 1098955282677465100) (lf 4765048839)) (node (lf 3825541129) (lf 1117002671837872200) (lf 8117459212916736180292) (lf 3825541129)) (node (lf 120410416439435) (lf 8265042160611307880494) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 122610311200804) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154239495) (lf 3277145) (lf 111056580591636) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 7896017190651223769104) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426781003847) (lf 9298059835337991585850) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 122608700391484) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 3539325) (lf 129749620555812) (lf 14429905047)) (node (lf 66524816023593) (lf 7379508363183486566428) (lf 66524816023593) (lf 66524816023593)) (node (lf 778331) (lf 123159932829786) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 1099000919389798492) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826971) (lf 136352529055784) (lf 8707746006181656166450) (lf 1826971)) (node (lf 12953526433) (lf 1080962874132037672) (lf 12953526433) (lf 12953526433)) (node (lf 15503777959) (lf 1062926485121916940) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 891787497708158984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 120952453365780) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 16913031292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 7896044232040197341236) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 945860936248999974) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971784716) (lf 3440993) (lf 91265370996772) (lf 1224996691971784716)) (node (lf 31339638464533) (lf 105562780467216) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449987498056) (lf 113262583201856) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 107758045659199) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 10939924496) (lf 828753596807315494) (lf 10537361547)) (node (lf 33539064422427) (lf 7896044218846057807900) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101304993) (lf 9150593986731289870426) (lf 15101304993) (lf 15101304993)) (node (lf 1139548161054703836) (lf 74770817384456) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15100813469) (lf 13087703092) (lf 1062950674377441336) (lf 15100813469)) (node (lf 11953940559313576148996) (lf 927847081589604392) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605524254760) (lf 12818284564) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3178765) (lf 8707754990291166740488) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p38759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x417c41c87db11524bd423c843b2425233e980883c908b088c7ec85b1014e413c019884524120f9c22083ff04463f64053904f006616c445287eb108244b4426c25d20bd21161118fd9014e413c01980b12362084400f92c9244e16c42cc85930b9244b4912825d0c12417c41c883d0fb61f8c48489230b1e488c260921d07da1a142c885d12426111496d458f8eb218d2111d2c9244e166c2cc85970b263b4c111801f004e024c467858b0b1a163c3428687243a472c97192090b9244b491292bd243202c405391b1209e00f497888390fb62114426826d25c20dec8bf82e104a20c7411b805f2426111c21584e909ce0d1a95ec22325c6482420192bca5cb4ac444e52e3a592489c467858d044616c497692f725c64b9491248cf919e489497bc5b12592489c11185c924124bb41fc88a50fd6210489692f725e1233e467912c87f30f9c1fc53118eb618d297fc5990b26112421452e387ce16c449187e311420fe2467c62904464b242e688cf08964af2467d2c90446489c90c80a7209e00f4467917f25c221343ed883925e14b861119219016246c4304820d0126007c2cd859304d60a2412348cf8446029c827803d016246c4304862925921734106801f0b6216642c985d304a2417c41c87db121216441f49213088e4b6a111d2c9244e16c42cd85990b2a088c896820d26264c4490485c90092489401790b900824c6c970917f0ba64bfc41c883f0fb61f9c48488cf07d6181c2c852e1a592489c111859b0b3244b4989931124120124017931b217201042e49225041a16c42ca859325c24b8c12391b1051218241138839107e1f6c3f3884d04d6027c467c8cf24314c6e3428687243a04c48e553198eb21ae2970d12d21720104964922704464c4c10685b1044a20e43ed8909109a20fc3f3859b0b324c449048049005e172491285931daa4b848d88609263248641f5809f0b2209ac2e882892426092c223842b096a4b3298cc5b10b321654467c8cf08d54b86111859b0b264b82110c20d04414c5e106803d044d4c563038630a6270c2c85c5311a25a011496492270b624c2c45287eb10820114978530f841a4c361838226a6170f9c20053098c1218c297ec1f902d1088e11191faa5ef172489680452411088e111806722fe083c96492270b6244b41288045060e48242e4922525ee0882111d2fd044644b2983c3fd260b18d4981c8a12603251c491422380ce45fc10785b104454bfe10785b1225a088e1288222a5fb44b4034921310821fac45283e90b624bdc91285c9241210cc1fe52f780d2484c2e8806722fe20e43ed8845009e083c1288237063a20fc3f389412592489c2d892f723f64bee18392f98eb61ae297bc021244e166c2cb868723960c6c16e52c9a59244b42e59209008a08342d8822721720c148fd52e7a5ce2132971c59b0b26094497152ed885e4bb297ac46f08f2484c2e8805708294b2642087eb114a44b42e59209008a0f9c2d88400919f233c4a092c90d721d6491152f38fce250435c52f1841a4b3c85c52ef8e06057c1a252ed803e005c2208fd925d7045c04852e9808642e2459c8b325cf254444e52e58c6a1d6c8fd52e3a2fe4b8614c8246a5bf19ac24e52db88f210a295ed12d2172172491285cb244e16c4049820d00824af482792cf107220f43ed87e31166248c96d52dd824604f296dc60707d6115c318846f0cd6044c24e52bd8b924894303809325794b66459895110714b5e01f82110b8a088a96ac5c100861002969c6a30e960b7a968c123027d4b3e2e1830b044d4b36381815f09e14b2e0f881cd0aee20bc4b188faa593142428e921d258f0fb43428123095d4b1609f92c3907e4b064958818a57f0734473895910614af62df803d041a0fac95e92270616089c41c883d0fb61f8c45989091006248c22b8459018202f431a863108de14ec07b866b2446130424e8445243a484c34285d10b214af61f584c5098e4874911850b033e116406087ff916625443ff44098096102295cc73f0a5d18de1f992b88c6718dc2c28632a577181c31a52b98c4a02c423452b78e920e5a957d2af10891e062b5866709091dfe3bf87910f01212e0a9836702c91fbe3f7884a915f23e4457529da53a213295ac96312594ace4a888b2909f22ac42752b18fb622a2957c9511229443e3048607221d4ab64a8884ca5571d7c31a4007800e000c304826aa55305540f451bd8c12181c8de52a78fce233a48bc5d108291f7e3ef891690cf1f9c43352a587de1022455c7df11554a8e22b92a19176215294fc63511664a764a8892091771fac45d529b92a2211294cc94710a14a5e2e985faa52b040c949c901252324cc406528f82b20574017528d82b6055c017528b82a2053c0174cbb81b204025f5c07304910f6e1df83da97cb2f941ad834d06b22faa5f2cbe519760d3c6034be586a20d745f2528983a207640d9528382fe060c2355281a4560c1c8974ffb8866110421e8ffaa0bf083411142eba5060bac9405043a08640ac17a905e85d70bac8a182e723b14a1e3cc879104ee0e6a941d28305fa0b9417c912085d70bac1809114a50b142c5345281a5024a0e94182f1060e444a941d13305da4732940d12323920bd490043fb87ce0fea93fd27f250200cc01b9010a50349fc7ba803d1ec949fe01a803b00823d9a93ec1f707b1) (ReplayFast.packedGroup 6 0x255c398876311f6258c43e82f707114c3610685bb26190e261e0838887170f041c5451b8abe146a28bc55f0a2d13862b084e089cb158427244e38ac2138a23bc56308ed11561f5845488b30fac22c445387d6114a257c3ed095d15ce2ae85728aeb15742ba53b38ace4eca2bbc1f70aed4ea61e493a8a573159c95c43e3878e0f8a9c8c56527214e2610a9388a6cb15a49b2538387924e0a9eac37125694ce62ef9338a7a707d49a453d18f824bc29aec61326b94cd61f99334a66f0fcc99b533d8d4a4cf298dc3f326354b561f392d4a79f16fc98b52bd83fe4af297fc06925fd4b4e10c92d2a5c30f04970532587e64c92491c3e9124510261f78408896f159c25b52b787924ada152c3cd054912162b584848a57159c295446d87e611b2233c3f308cd11961f9846486870f2c1a1434787960d1a1a4c3cb06910e761e4839c872f0f241cb439587920e52124c2150491091610a82448497085412542d984320b6216ec21905b912fe1fa84be84870854121442b87e210aa27ac56909e913ce2b484f289e315a4278434187960d021a2c3cb06890b8610c82e085b7086416d42df84320b7a13fc21704fd10b61f8842c88530fc4214442587e21092213c3f1084d11a61f9846888d70fcc23544ed8ad213b2277c56909dd16062b285808a67159c299452f8ace14ba296c5670a5914c62b38530a5070fcc94153af87e24eba9d6c36f27594b362b492cc836f08640db52ef87964bba9e6c06b264d4f2e5f5844ca793054c0b342478bbe091a418c83103994f1e02183fea78b4d441ff53c382464e8a9e0c59f0db94e660aa939902cd21ce4a68872a77f09c41ca53bd830206b29ddc6b707fe4ee64528942a76f04849d153b59036250a31cc6390c7e16ba9d9c18b25714ec6033807308994ebe03985df085903be07780eb005d0ffe1f383fe8b4316840129326a75b0f2c37c8153068915de2ae87c10aed4eae2a88580a50f0624943539b82aa4e6a072c18b01ca07a2416c89b10594ea63a083968af715742bd53a78cb2195c2d74f8b8796054c1a04f7391fe252e4a6894a98c7036c6314f65a74e3dcc0d081a31ec93dce7c5819d1ee54e9e7bf8f6b033e3f9a9d2c7930f361dda9d1c3e7008604f49a883fea7430fd41f784cca73f05fc06481aca73b1f143218778a73715a437f842109e54e662b48beb27121bfc2795397840a05a29cac44d08f210b29c9c565040a1f1c2c0439987920e629c8c2050b01215e4468856a71f05949c6c1f903b206c29c5d387271109f6170802f04fa06241cd538980ce09229c3c5dd0bb21eb29c2c271072d0b1e10982c682cb07e40b253838e820e62672cd0917660e8467252c98f8a4b221f1c7c907c54e062e880570bf64dfe040937d923a1fee47c87faa56b0f1c10183e290b34ad442c537b81b20a5a1cdc3c907354de61e4874107354dde108809904cd4996304861324c94dd633286610b5d4dce2698504a6e3084404c826ca6df113423f842ca6db110421d925ca6d711042db83fea6d31e6c3c88726a6cf1ec43b1536582aa13c2951c3eb0c264a8c9ae5363807e10029b0c1cf03b2059a9afc3c90d2e1a6c1cb535d8422027c136535b8d321322200c5bd0801229647c88a4a6b3073c0ec816ca6af048c020830b259e4d56961813c903723e440d53538432054409482490b3e0b729a8c8a7103b223440e534f8b3a167c3a64beb8bbe2faa428c3c70faa08241f148478f921df2406c1f50f7a157432783c501b20dec47d890112c624cc417885912c22034498934d052e03fc080867104c2174c02a8099006618242d9826d10aa214447c89470fd2243442380130b2208dc0a286eb039a1e3c0b8872b07354d3632783c501b20a52497c95712b224ba9a5c7b507b14d262ae87bd0af14d1e2dd8037261d4c462dd9310a68b16fc304821101324c5c1359343a55a20e29a0c3f10ad615a4216533f854a02ac079846890c7027c135416f92a2218a0b5c16b03a205ba99ec131097d0cbe1e1832ea6771f9c44f52f1877e4bc21fec03907f9091e10a80730542091a99cc33317d54cde0538466a66b060c0bf8466a66715a4947802f02fa07a2998c88f265f258c42c532d8dce4bb2995d2b5117d4ca639e873b0b5d4c9e10a8246a64b029c2344beb842a2faa991c3c707c54c860e180fea63f1cfc2a7877ca63b193c1158296a637029c23544b78e8612dc29753138aba07dc978857925ef225c481c90512054bd61e1835325e307dc1ee52ed878608ac3278297038e0cc2971c15304060dac0b652e18e7205ec1c452db87921d24964c6570f594af62b285530b01472e2b383c90e961eb20dbc6a502620b720dac1b5039e06da491c5d500be105a422c0ad0b4616842ce827f030a00ba40cc24f20be1fde03f87eb90761f9e4a987f68fc7011c3edc10f01a5088e1118fd9225a097442287db243216c43f585c9244a181c82f883d0fc6248c31a82231fb244b412e88450b621fac2e4922520be20fc3f388192592489c3ac92230982487485c8123061604f23f5c2231fb2482422088450fb648641f585b1239621043f588a507fd472e1118fd9225a097442285b120bd22a644e83fe8e531d043d647258e521e4c3924845806e44b23edc8450b3216543ed83e9242611e423447db908a088c7ec85b10b321654896825d08d2)) (q (ReplayFast.packedGroup 6 0x6040d854b38de20cba460c8fb0af1138e27188c0a963207c46354af830e07a29f0d3e1020152b641681a6904b14f441254ab82aa4d2aa54c47708ea174445d8458a94f12c496654a582f20e22a51c0bd2943201c45341738fd2215209ac13502e5527e2fd949d8fbe227aa4dc74904f20e6aa31c3c928c552662ed842aa92f128c2665495911a05dc39781cd09ae145aa49c1830a9206ca103c7c7040d520613b9480a923239c47e548f83f206b2a46d3f927a1522e1b58850a9130f6c0d3882b112d521e06d80fea90b19ac15b5483a86a0ffaa40c2d5005d1a7e34f8704a8ff09c49bc543d82ea50f242cc64f263a2164338547d82fa05fc017543d875250f2410d291104151ee4968670a8f31f542c0547783024de2a3ac1f928e74d840d65471881601dc226546f82fa06c2a36c40b08ed51ae3c9879b0ef951a64038928a8cf1bec3d654658caa11d2a31c7450732518634f87aca8bf195414a545d8bf6516e3ef883aa8b34a0c2425457912e240c2bd48bb917620baa2ac03f0181514e3a4839aa8a312c4297879b09e1513e0a98168a89b08243e38966a6d70364327936aa8230ebca08544b81b203faa24c53d288f1ecc2bc544592024a4447d932f01b2193ca21c95904ae0402a20c3af283150fe130934ca87b1cc41c552a98ad24aa23b2c7b507b61d94448c92b112150ee462890e89c723542714801818217ec3ef8800a87307dc9cc53e9a7d219c2a1bc4b126c9507e3df941ea86b210c4535433a52615eaa18d32f101150be13a8626a85b12e495c542b81c611daa0cc1ef283150a63a5853282e705cc0d240cd8c8216ba063c0cd018e00baa13c15306894fc632693f0a84b0364a11c3db27f203faa10c64f283f4ff4a0ec9370ce120b6416895ea8371b0c3bb54198a7a4e629f9d3f302cd505e0e981e102cd50560a98346a827019c99353d9a7b215e2990d321034d50463da83daa81f060c298540d80fa0402a05c5df085550260bb853b0e5e1462a03c8cf0c69501640e88e2a80707e40d75401831a1d2c29853ff83e215e29fec1ef27f71efc1ed53f9901e225a9fbc7c107b5204e409813ca7331f049cc53f582d64fce0a98378a7e3036c23a53ef8e7e14c29f6c64d27d7103423b4937913224da103c20712cd4fa649a857aa7cf07fc2c053e5a70a02429f1c579126b240c49a53e1917e20229efc655052d4f7695388a2a7b704fc00880c0a7b31d949ebc92b11f94efe9e993aba52604029cad39507b14e661ed9395912e240c2bc538b90ae20ca9c2c06300ca07a29c0c7e9105d4a5694a93d2a6f70734487536b81fe19c44088936a6af17049dd535383f2059a9a5c41b09e54cfe06d8100a65b057c38192cd09660d2409882dea63304c435282dea6271d8c2dd8764901b0f24406427d843209f2454c5c111514c3e1f99394a5971574965530787ce4c1a97dc21527314bd621d9380a59f08549c552c987e64cfa951c3572659206601b8818a4fb00d409e4cbb8b764c624b6c5c325f5163e2dd858e92d70efc989496987924efa4b3c565275503962b380e492cb00e49b549638e7a4b224b0c09f254525661e2937a92af0f349c2495382a64d4a4a8c3bf26952536106935688030f9c20043fd87ce0ff2431c61310c5245e1f48916928f010496749418b864c3a499c7c125e9241637a871e8587084c161421f841a087a1eec3bf07b90a561e2829484d30844134426d842209b2137c21104dd09ae108826a88b70fac22d48f983e632ea2bcc55d0af110461f48410882f0fa420b433187860cc211bc20f046d08ce1078232846b083c11a4239841e08e214bc3c5052d0a461e2829088af0fac22b432d87860cb2195c3c306550e1e1e0838685270f141494225841a0892133c21104cd089e10682268593084c16442c584260b12475c3bf24f90f661df83d887af0efc1eb43d5877e0f5244dc04307f512b61f684ac88270fa4209441587d2105220cc3e9083112a61f684a889570fb425545158abe145228cc55f0a3111d62b18474903f226c40f489991362262441c89b110521de44d887690c3226c4304811913620420e6c905039920ae482882a918b2414462488d920a23aa407c905101d0536446814c80272234009488b911a222a421c88d1085201e44688068ffb22343fe486b911a21aa3f4c8f90fd123d647c88f491c323e4470480591f22012468c8f911a11fb649987ec926324cc49848c39266230a42ec93310b91a4e4a6869291ab253446a492b92b2255a473c95911cd21fe4ac887e9217258c48547f392c61fca472c96311c922fe4b188be90fb258c43e486f92c621ba3f8c92b0fe124e6495894091e724ac47948df9256237a444c92b111121ee495887a91e3251c47848b7928e22da443c947110d200e4a3880291b7254c46d487992a621e241ac95110691f664a887d891932544464478f92d21e3a489c96d0f1d24464b2878e921f25ac3c7490d92ce1e3a485c9610f1d1a4e49c86928b23243c2c84909921a164241bc90b0b2120d648485909067244c2c8482f922216420e6c8350399208641981cc903f20dc0e647f3905e07320a6c82102991fc640f814c80c31fc403047ed8fe60182009c7ed00251fa63f480128fcb1f9400947e18fc2004a3eec7dd00251f663ec8012904b07c42ae857911fa25644128175034a) (q (ReplayFast.packedGroup 6 0x39464548dbf2be222a4ab98e512aa236fcad182e31c823794aeb8d931c75575eaeb894282e705cc43155a3aae60f241e582d905b6046c34d95a2abaf229496a55a39cca39447208de51c76575cad195f1850a3982aebc7a10f3257061428778ab47010c1e483c706121d6c6c98c851926250c1d095a2aaa3575c454c2b91bd622a42e285c32b863c3417183111d96380c12680412b165542ad9c019004e034aad7d30b260618c2ac5c11b2b654be62b084ac9ec338441124e2187920f2c34d831105b5384609193549bc306440694db98c1218d41d4935c9b271a1497c496587920f34ae048a9abe237846dc804507ce37ac12888a91b26015422095af12c922a60228deb04a20f241e580471152389c34d82e105b60084171821f108222941ff842f1be3043c04848a9aae6384402283e71bd6174c10783c907960f343428f6105c60b6416d80270b4a09fc6f88f45115220d430482851c413d860228deb04a2087c42088a507fe3d1621e8e169bc357c40228deb04a255cc6f0821f1082206c45283ff087a4b7479c4f358032009c74ec11301a53786af880451bd6174c128957307920f2c1e682e306160b6416d811b004e19fc2d2869b04fe378474e8f4520be0f9c6f5820f1072232441a84af0c12184c2848f612b163cd2af8c2b92be20b8cae1830b1c0557c66f582510442210440d95731df2380c02092dcabdf0f241e6861b2b81163e304858eabdb067caae48cf919e18c2ae2c43b2b8957ae1e683c7056d57a604d8456abcf17442fc55e5a8d24aeaaf1c75f1c5557862d2827eab67048c1e483cb2ae60b8434d8f449deb026404d8e912b663bd2aefc03907fe4cec03f55dda56222741ff55dba5ce0ffaaecc5b92baf16dc72055d58b3a191aae9c7df0bed55fe022957eaba3186499255cf8b4a1b72ae6c3cb078e550aae5c2212b93516c2fb5483808a520aae3c3c907960f34ae38242a907520c11255c780420b842cf8244ab8b015c04055c387920f2c78695611d4d5706052827eab7f026405e55bd88de245aaddc43b2b73015cadbc0372b2956d602b95acab670f241e695b18c4a02c413f55af914e1ff404055ad908256ae3fd80809977551c65d55a9a8b617e2ad3c6091069569600a92a4ab47206c09f55a18c26115aacfc59d08d137ae6f595312a6949f609082f72b1e4ed493e558f8b6a0bdcac7559d882e162c256559b895a566695388aca8bb16e4a2e821eab2f22ac3ee55958102564e3f3883b20bd564609082f32aa14b7e23780f725bd563e3438e7eab1b134c208558b8c324c6a715c5bf044e233c95d4deb9c5637aaac4c01f01a5561e985953d114d561604d958390822014060558188f218daabfd483044d55f62e88410aaf3147498d4e8980d210aa736c09b018138ae73695791d120b8c715957b80824d52abcce2b00823a2417185b9044d55de2e595758092112c9524e7f8e1e1ada736c123024239fc736957387920f2cab8c1310d4a0b82ab7c6190c8d55b602492a4aad74c043175569aab202f2ab3c74f0c8d55964308912aac70d5409e93b50d6d558634d82daaabf0e84642555d81320302aadc60926e15566401883caaaf10fc1ff5555885e0ffa5b5c1ad033a2d6e5ae8b5b07462daaaa9c70f194d554609e92c3043d553e21d85d12a9b015c20b554b808204f49618224a9ef0114a7b55498d22049c2565547927220faaa1d53706f13a2671585b91bd6550c71580411d12551609e92c1107e089aaa1c3c90796046c09082d91cd955062e186872a7f1adc4a2c9452a7b210c113553b83c607540b45539a52653faa9bc7990f4e1c7a744ce891cda37ac1798e2a9d130f241e58e88aa6b078c0ea81669d130b6c34d8deb1d120c2c715553386ea05a2a98c3cb079a54be0338242aa5b193c338552b875a2542a94c3c10e62242aa93c3a302961bc415d834d065e2544437888eaa4b1efca11c1f32845548e44c8912aa4301141fc951fa86a417aa30c6a328c1547637382bb06a20cb2a8dc041043d54662e58408aa2f1b0c36a9374aa2b08140aa85810f2613caa89c61b0c8d51960719464aa234a9c2c8544982aa059a0e1c1c302014f5e29b872f0f6607c4a2483b127ad543e0c6874b0a5d54363e186cb0e45542e2a995098f9a4f9a045c17f02fa021e0458087005d541e9fc83dcaa0b05d43988388aa071c041a455018f8253faa43c1f5290d53fe0fa857aa9fb1bc40a58330a9f721cc44054f990fe2442a7bc5c507fd53d643b8906859b4a3401782cd068953ce3268670a9e31b9c19854ef898614caa76c70f0e2e48b2a75c5ed186d53a60d081a3204113d60af84f4a9cf1b9438c54e582fa06b2095c12f025607a2a71c4b90ab1538625884eca9bf0f240c081e8a9bb06041cd54b3829652caa4fd49f07fd536e9988294a7ef07dc9fb54d983024e0aa3dc90b28f520a632780d9104620a4a21d32f2522510a990c1ed101e20ac99054d781b607b4a2494d5a52603faa69c2710735208641080fea9a312c427854c7a98e061c16c54cf8b8e1b72a66c055046d531e0db94c705b5532e0f89448a99335a429e8bb2a98f1a8c29754c591862402a61c22905720d22a60c2bb25c152e60a594b8a97f21f497054bd82be13caa5dc15509e54f5e9eb8762a97315841e086f105760cbca5bc87712254f663d993d8a96b) (ReplayFast.packedGroup 6 0x15549f3487f8e9606341cd486b8c0e204e2de95ae8e530e7c17b92e08dc701cca0546539ee61c62305c7cb0e4d16463e28728881f52742fc4407887a16dc118c71704aa17ea092c12500923dd49aa823106123e62118c231128601243428fa3049716d473f423180923dd4018881b049504969aa894d0249052602f8234824b4d542e18685009200c4092962b081d04969aa85c30d0a012401881251efa0c04113883f12721b8c35b4125802e0124092859126aa170c3428405080e00c400c80150292417c41c883f1076232449c87df095a13447c484d31f0610ac2e782311f1a1c3c2fb86b30cd6559a0a4c1492bf21fb20a4cd911b2a170c106868507da173c329846b1f0a026c40982e3044e3dfc41c8841107e23243ec8835100a24e425784ad0c16183c35c86b70a2605243ab86e52c3602f4487819b01ae0732409c59f05ba0ccc3f6c2511eed194e2e186850a1212bc46988430ca51646024812326aa164402481230b861a14018840f844e170c41f8939081e1ada371c7131f11103e3878f88846325b47bf4125a6aa1a140248031024a048c7ba85c3046220fc49c8f890b2239fa118c5c30ca504969aa81250d0a10140248031002a08c47ba8f85041a170c04d840f1072194e1138591860e3dfa207c59d0c020fb446488350fb212b4268840f2c4508c69aa894d0092167434280310462234c40e824bac2e3e62118c4050092005425689091f45018604c8211255a4dc4030826a824b18043428405009200c400c801507da1864312962704960ae40928f751f4e3e4c09185bb04220264afd88d126e209ac1188061106908c60248f750062204a030c3ed11921f6425784ad0292037c118840f25c221fc030412584960ae400a80190062012420296270c4a1864300868507da08342e18591044e048c0928839107e36546c88f8d1ef24ab441a893912da4d149b886b90d6e194c39887af0dc62444376c87f0711092e024824b0b22049c0918f7a8b23170c00a80190062012420296270d0a18643128227107e24e435b86b90f5e083430083ed107220d4464859d095e12b42af84d10e5e10ac2c886ed1f86134c7e346ed8dda083404c93450fb20f14329814901be08c420787ed0f1d16467e48fff0132103c3ec424b802a00640188049080a589c31286190b3a180434283ed1eea3e9c7c98f95024616ec108809911a209ac1448fa3121212b446992a710d6004c2c882c704620c741258f9092131344269962891a3167430083ed10aa4a6446887e9121212b4268840f2c51589eb13962bac560bd417b8f74ac573dec1858f94ac4f0b8c31286190b4a167434283ed05be0b741bd96271eea3e9c7c981230606084404c955b1f2e215419988d10fd23e44256805f09a258a62158f9cac4f189430c8601041a0c2c2e183011f1a3de47be955b06664a647bb85d312114d560248f8f1f5200c400c80152c4e4d52af9c1232a894d5609193552be5589e0248f8f1f520c147f55625a6024b7ab11c42b1f055886256961f801a105ab0ed5990951586e2e183072b06089ab0cc70f09fd585e184819d25a1585639f852aabe716e4113905f05e60bfc1288fd51fb63ef419995f32c27167c1245611860a0674b07d2c5044d583630c8468ac171c3c2fa56098c4a11aab03d45b20bd58162c6845aa5bf181caff960325be18c2b01c09b0179025e1f68125012e1f62b00c1830a6557fe04d860708ad57f62e8843b00ae1052afdc3091b2606744a1881b25a157e61998248abef1d043bc54cd8ba65332afac5d1087617eaaf9c2e305fe0b741998fdaabdf245cacc84aaab0f0ccc16e555191a64a7e40e813c9e8b4d549e746d78f361e4c36b87789d7302bc058839a89eb1c0c27a4eb18b2a164c23c84291d47007c2344dff8136181c94f8456910f089c1dc8887107937d601e80371ed9259613b81890729219e09382ed05922196aa8822690a701041be812104da214c956886710720b242c382268587259445482c310ca37d475182ed05e637fa751c0450b8a089c42088a507fe206c6fa8f45024204f26fac5c5008a37d47518305044e210440d814103423ae426192dd1d6121964328c40aaf71714719c045044d21967198df506163afa161c9651152372c7538deb1c060b0c09082f300823b6cabd82270b0a161c2df8f092bde3a441be951b059208ac432929904d155ee7538e0302420bccabd42c382420bcc02082851e120a042df8edb1d22089c1be883902de0b0aaa8c16f107152260f794889c670bd41798e269c5f049c34884ae845f37ac10783c9079a08bc11688330fb21804049827e9b7f0c7c1b04c418b8a0114ac3494f9132253a4b2c8a91c6639046df95511bca38ec1778e411bd60f241e583cd12ca38bc1be8c412be631c24b2ce3b05de04844b255f384562f4aaa8cde52aa238ca442c16f110957c64a7889907b9568e3dd83dcaaa3048417195510b1a161caf895f31c75554671d82e302422594717837d00860b24435955092cb57bc4b28e610c0216f4af95551914e1004af84cb196e632d41d08cb09ca31fbc45348a987920f2c45495511c8236fcad182e31ca2399434d8de505c2562c00c80211bca010c09e92c111460ffc21781132bea02446cc55f5887e395aaf9c04307920f1c98588a711422074980813f0c6a575e1d783a919a1)))) (q (q (ReplayFast.packedGroup 6 0x162c78b48698ba2174c2c185690ace21a46d384c50d32596c28684bf087a046c9d1486590ca0b1a434d3bb10d253e46fe48158fce2052a7cc5d30ba2366c2218583006e0974112884110361fec040800d29f121a6b1485d10ba6162c2e7963b1cf64e2403395f9063a3ab46fe8127058e21a440d94f9906e50ee020813ca777160c286843d2786596a78bc04527753b3e75693af1ce1369e2b4856b1d024ebc78b4d9b8ad215ac6d393af1b3539ce35485d10ba61e5c3d2871f2aa6595a719c5690ad63b3c9d78e729ba315a42b58dd09c4b00dcad64e0f80aa5652705d29b0fe937f62b4856b2c9137ce958961e9bdf15a42b589089b7b1ff44584d9786660b6a6c4c5c9081120deb318dbd106e0a147124837acc636f46fe8e0b1bd208347198d891c5259a4b2d85b907d620dc3ef96631b7a044c6f485b92cb615942b58e1b093e1c3c33585f49b13382c7198de90b72598c6de8d890b2616542e58e07008a50ec70783ff113a229c95688431b2e0a046f94d978b720834431905f109a0a241288d97282637baa1dc5670ad6029c2364e338c0e1824b338e0e9c1750ec70396211c3536266f496631b7a15a42b38d891c2a0fd499e84c51bf2381c6fe85b907f22274956820d2cb60f9c41a88a7108616e41408e331be60af49ae4d899bd2598c6de8d891c0e012c2638e1f2c96383c28585690ace4a946aa8e1b09a611147054d899b1237f6b258e0e9b1301141f685b9041a596c6c4855b07fe227445388a1255a4acc41a884326021a3434486911bf237f46f9809f26ba218c22b8459044e18c498383a702f60e2432a866f29f137f62dc905f04b6094412e8dfd1bde136c6cb566b8226127ab34c5690ace1a143438e151eee37e2b32c43708663c0a94ac1f52529569e10885b32b4d598e2888de890334c1c3a796628a231444b2d803d0b7215942b3856b08ce119400f859d103219ac15982ab09364c9c2178def04a2599240cc5650ad6127c24c80f7022e0aa421793271b2e37bc02a8818a87750ec2198e0aaccf58c46f95665ab52417aa4ed49d07fd598e2b285670ab20644b26d64d2615598622083fc846b174c02a8257046921362dc884cacbb16e482f5655822e126ab24c5d30ba238b49d78e4aa77710f49dd55a5887a0ffaa19c1f70f820f7497b85768e1b52841ff4511a866383c3868e1b2b4a381c01f85b708660ffc44e92b10816596c6c485650ad2156c2b3856b2c921c3c38587151c52130c70a84d31aaa105c6a48d571a4a144c288805b00ba11c4226890f011e07340fa8b12ac93381c01f85b707fe227c3ef965b0aca15ac2fa866b0932127c08b844cab4b1e5c3d284c71c52386c38f870f098259542698e148e1b383ca198e0b0e1a5924703965d1c4a172422285690ad65694213565d8ad615a49d78def2c76365c02a82570066130470a820f01360facb2d85b30c0e129c41c905f1bd1129e3ec84a710695926705943b1c1e00fc2db94330ad615a49d78def2cb64c2c44f87df2cba1d3cb308e250eea592471485fb0e1e386ab30c8a12602597e2db92baacbb50cc2b3856503ae077c05a9651835a1562b24c2511bd150ee2b4856b085e110421380691b2d1c3605a81d703be06b470581e503ae1c34703963b02cd1c3670d809b0aca159c2db803f087a0ffc44e92b308b2181c712870d2c9238a2386ce1b087a15ac2b48e0b275e37bcb2d8d890f2e156c3d285670d521c34387871f1b2e112469f470d8b6a015412b8033013611041ff889d113e4a6c95987df046e08d422c84550bf617e437380e30c9e183c386943b08ed50ce05a81d703be594470f81af2865596e2b4856b0ba617446f793af1c1550ce71487970aca1e9470d871f0e1e50ccb2ccbb30a7235a2b10c443086e365cb1d8e0aa9632e9429c8d42a867159c6b14d33a96211d22b8c58d0b1258822b7c0db03ea143ea1981008a1b15a42b585d30ba239e49d78ef289b7019c1998299048513662b285690ab6159c2b58d331a8634fc69d847308e215c42b7850f0a1a136c26c937aacaf15a42b58e83275e3c6a793c5690ad63a349d78f26acab15a46ad56539d0a4ebc78f4935926a19c2b28ce1f1c1e026cb2884c51c0e16dc01f930b114e201c06081a31c01594670f80b503ae077c0d785671c2a142c70081a317594c5e2dc9316ac9f068c060564d914e201c060564b8ace15ac99b56498eea1562b23c05f0baa10529dac685276a4b42b22c1130935590e95387e48fc31f8445b95feac831124484534180d24d02b1fc6070a16114ab1dc5690ad658ea979d2f3114558f66518b610a723282b1dc069088e109ab1cd57502cd58de2cf82dcac6b15a42b3856b08ce119401396338b4a12fa94fd29f114d58c62b3856b0162189423640e18d360b7a06ec0dd01c21f62b17c5690ace3ddaa8fc0452a3e4c2ab16c6d90ef54ed69da86b8ac5307940eb8168a8bf038ca2f5627a6a204e2b11c50129b7236c44f52f18f824bc4071865529b5586e2258166ab2715942b59593093d56be0f281d702cd564e0f2856503ae15ac24c808f02cd559e03b8166a81702f440187e0a6ab1efc1eb4fff83ee1f043978537075a54ac7e3c8910ec53f0eac980849f0b13ec27e8c2c9eef0fd499e4e7f861608926e8cdd1275e370a6c8c5670ad6244630c8464921301a421348d18f8e) (q (ReplayFast.packedGroup 6 0x182413554af8b82555aa3cc51d08d536fe38194bc85cf09341738dbea76b1b9c197534184e221fa99ec579298a11da088c027003204440d580d2a5bb01c4213406d80da07a2962d2c5215a0bb483e52c5860a0bbc88e4eb387aa4cc44ac4eaf9d5e0bd417990dc9d5f42a418591e29d4b09446f54e8da8c20b7a743c21507e2177c9944d8b89f2362a742c39f07422d9a741c39f07422d8a187c2bb061d3a0632f85ae9cfb0364a6a93d292d71f044b54e7981b6193423b4e75841251e2738c0af0a4a11aa735c7950f3a1dda716c7c30e3d039610080e5010e371e2b394ae9b8707f49914d918da61c926c5c7b929cd34de020830b27692c0618582f71c692ba621993c6801f003c460c5cb03ca075cb1c400f801e20da06ec4d32a91003e00780dc89b30c4416e40dd918216dc288966501ba3adc09093a305e6396a06ec8c10a2259942db962f1e7a396c09192dd2745003e00795af00ee230428896650b6e010c1ff88a311be229c40e889d2562045c57484d32c52037426c8e551d66048417993a289b3037469b811b09b24e8a574c5110a1a15a42b384170a0a1404006805d00b61c543858717027207c457485391aa92ba60f2856903ae25ac2bc88ff120221cc948833102022ba45808d3b86d605a269bc5690ace295e34c84be918307940eb8167106e15a42b388c11dfa1a6425f8e45023616e40208dc72a89230641b8e451b8e01042dc95f290331a6c36e457180824b14112450b85fe089206ec31101b9136626c8e35060a3a9226cc2f305de38fa06ec79f03be1a6c19982dd05b60084757400f9d0607940eb800f01ba39e441b84d902cd037641b85710b6e003c28884371b160fa428685650ad2156c2b583ff113a229c45192b11192207449c88df0a163a1440c8d3b1d02134c2558a571a6234dc20b80dd00ba10dc09c93730e2a05dc0f887f3118134ee2b4856707ea4cf42618d3a903315a42b3812302423a047bb8e708e67130c38f450b8ae2144421b85b707fe229c40e889d2562003c28685650ad2159c2858d351a6e105c29c800d0271142e2b88511086e16dc1ff88a7103a15a42b384d31d020fd499e8e7102421cca007c567001e15a41fa933d1ce2144421b850b1cf216dc2b883ff114624e441b958f1d1a04842618e85114e2074399c139034239d22b8c0451c59003e2858e790b6e144421b850d1d02134c00788cb254e22ac45184170a2700041ff400f8a223a0426988191cfa003c6e19663024612b425586890e66144c28888191cfa143421b850b1cf216dcb31803b2b4a2274958841108e2105c02d805d113e1f7c205844d1b1615942b58571022e127a2b8c5650ad2355c286855b0cd612542fa8b130e2a07d49bd400f8a22102c285844d021e134c73c85b7103239f421b8d8b07d214342b285690ab615ac1fc889d113e4ac495987df082e10442b8800f0016017402d8471106a116434487330a26127c5898d570cd607d42fa81cd0e2a243a69dce712b1e3a3240cc511086e0fa428696311cd60844b258dc32cc634ec6c88e870b66182440c84c709823a34740812309a61a14a8884ac903358c47358d911d0e1824b258dc30132598c01d88191cf134eeb258dc32cc63a14b188e6b0a2210dc2858e790b6e010c1ff964b114e370c40395ec8a1707940eb961a89b3144421b87970aca15a40eb81df0f4a159c2858e8509b239f4b258dc3035e067c5ce8ba1173e13e429b94b1174e1b2c38f450b8a2210dc3cb85690f4a131c38f93411a7613042698e8089b3144421b8d8b0ad2075c0ef8e8509b23a3428584c51b8606bc740819f09a62e7226cc4370f2e1e94354870f0e3e1362285d64b1cfa15a42b384c71d0a112c2628e8109a6142c69a53bb841a251c9a18862a6833a343878e829b8f0c2c1828eef060a4b7476f81e503ae05a4288843705e60c14171879f03be13142638dc70d3639d4033833305b63abe12182990735371e2b481d703be3aec75984d326823abcb2581af1b8e067c2258b9ca68315a42b3850b089634d296ec3051dd13b8645788409d9f0e8409f484d806e213273dc33306f1144628895ae9ba300dc48f8843109914466fe8ee11bfa392c2888dd1021e011c2dc8e7b00ce0244217844b1de601141ff88a71086089c6d3c305106d366ead482248a23366c2cf85b90a22369c719c0412c21369e2b485670236048c25f8da69bfb11246f74d9ba682392c9a08e7b1b364eec41b4d9b9b3620da3edc047014a1f6a6cdcd9b1d9e58bc6d38dfd1c663d86020825b1d2b16e47b04e7390364b726cdd3411cf6019c0f287a50572366c1a282489b374d0473d93892826392c41b85b905e6366c1448e7b00ce0a6474a8e731ba237c60238df09ce701047394d9b9b3620da739c099044e20e4956816f04d616347394d9b885e0bcc2dc812108964e8c779450d8b9e174c2e895471b364d0428688369bfb4d04a7c450d8ba61744aa38d9b0a1a173c73d8dfd27770bcc17f8ecf277638caacac4bf0999551e03b95ae9e4f0ccc16e80212bf13b3e2b4856b1d9d14362e885d30a1a595a78bc25d04493ab601082489ce70c741998ead02420b1a434d547044914362e885d310d23c9c739850d1e2e37f2739c5d10ba621a47938e732c52173c0f281d702ce0d9cb1d93891cf553e673d93bb80ce57e278bc70f0b06) (ReplayFast.packedGroup 6 0x1e743ca962cae730fc41f7844cae6f5cdc1d183af17015cde67583a117815cd609884ccad1b5a341705733a9a21562b98d73107460ebc5c25731978e0e84677570f8f465c3ab5fc5c7103112ce25996be8ca71ee43294f738f7213e47b98d8aae5f21c4584572d85ba16ac945572b83b20784059928aae53187423d84648ddb1bb49da488387821b9c1a882bb122621dc4419727a76a07060e08388ae4b152c3bb57238306500ab90cb0907622b6ab8cc05f046d21c6b8c8aaf07522bca376c6ed10e15bce0e88580a81f1e743ca86c50ef60b4cb794b97874a0e9c5cb4aad87560e7c55645498a92503ab8fc81d123d5c1e3dd970698db036c06c8c6cae3b217443a571b808e034ab8cc3a3075e2ab2a73c6b10f5e07cc1ad952b129f253ca7357178f3a1e542a8962cae2b185432351c9a16247241799122ae2707dc2bd57118c8a16ba07dc0fb0af15a1e2a3877695cf017cb434aab95ce0eb41d78aaa95cf2ae41d58ae6ae1f11fca5d570d803600a40695589802a5622a0dc79d0f2a506ab85d45b04415c2621995e6a04341f401e9020ae0f1ebc68d56b1807a5ac2b82d21308664822b81c3a5199d5a363d587a902525a32b80c27701655bfe070931909995bf6022804121a95bee3dd83d8adf32e4466a83a91a355bde29c8d02adeb0e8c5be56f38eea0c62b78c3a316f55bbe2eb842caddb4a6ca664cd78d360b725b4cb691922335c1d28b92add71ee43dd8d16add300cc01a9020adcf15642608532adcb10f42218fdcadc70ec469056e1a46a11047f256bd8bae109268fcd1f17260ea466b56afad7a5aba5c3c39f07560eb45c356bb8d365aeab6fc79d0f2a152c3be4a5f94be2966b6f96e109f2296252fca5f15355b8627e96dea6df4dbc2eb844c977313dc5dc4a5f951a13dc52f56df951613ec52d4cf389fa13e46794e6b8daa39aab6ec3ab075a2f1ab6dc3ab073e2e12641cb4d075e31325b4d6db16d20e8464156db87560e7c5c14a3d8c3a11a24cdca3d13360eac4fb56d9814602840f45657802a005c07a4d7d857652ca617cc3909ee30ba6a2d6112cad13863dc81f109c11fc63d194bb0bae1fc269cd4bb1a7235f427b8d449a7313f427c8d38a59713e40a592ca868b0b2c9c181d906895aeeb5d84ccadaf11047b856d582860d22b69c53719414b2e29c817725955b4636c8778ad9f08aca7e56cd918a225ab24c5d72c915ae61b396b8ad97167c2d28668ad37152c25b48858db25a6a1a1c8850771056e1a2834302b64c9ab64c21504320d0ab63d5290e620ea4b62c9550ec51fde01b87f710993a063318e80ad871aa426644e18af6138447f56c185a60e62b5fd6bd0b5d13864a584e10d52539ab5ec3f507e213b2b5dc21907ea1a942d742cf859e0d12270c6f102961e743d188d510e61382b5cc2cf284d5ade1849160ad6b0bdc88e56b3885a01c41a456b18b7e417a271c0db09c55abe94784f289c31384a5984a305721a9a259c4b326c95ab625984ec8fe35844a2484248fcb1fc43f256ab81ea07a2b54c1f1155d5a9e07184e38296138a416c72f02ee1d8c41681a489c7103437884e2acfb1e543d1967cad4b153ca0756a38f7215eab50c027004203d2b4fc15f069158ae3ca87a30e3d30f63dc8c3c9ff758ac7fd54b787861bc4a5b94fcad3b073c29744e389c611da2bbc53d075e15dab4dc5570ef55a662a884cead2f435421990da8fcf07641a447dd8fce1f729cac7c12729454e3de857a8ae71ef42b94eaf9d5e454a9b6c87306613fc69b68ff0ad2b1744a2e5693808a4c2ab48c4032d1f1b6c2e64fc3806e3f0ab46c12d03d15a2e9569370ad131d7c3ad922a8ea31d4448556878baa1062b42c037109a10ec02b87f6ad07057c1a35681808a0892ab5d56b107903ee94980fa829317540a4567f83de0ebc4a8567d8d9e1c7ab3dc03d2cf656fa001c03d000659eeaac905eac5758ac7c782f31fa959e696c8458acef010482f567586163102412c7b3104959ce0378248a2a7454c83b82f7223159c698c8348acdf35b427c8d58acdb01cc993533ba6760212b2dc06f2cb54abe95785f89ff758ac7d446538d62194c2bd4ff19ff63fc2b34d00108663fd2b0fcc372c3e301238cc7af0d621c62b33d06b05ee43c2b30d3030801596e19c8248ac435884b2d8f9b08623e72b2dc439087e4512b2bc16109e5592e0fb961eac9311fc0398428ac7321cca7e562986f609a2b10cfa3229210d48a748eb806a3e6a2bbc57725ee23aab0fc7c128ae23aa061c553093d02fe09584be8007030c00180be9ee73dcc2bd561b82520b72b0bc1fb035958460348428abf71a1c09082c8881f103c1ff55f392921c62af6c5970b260cccafc802105c156b60be813290cf1a444334f45807a3d12429c2ef10a54c1e2de93069d6707cc7594d938612364aad2c5bb2bf556460209590aa630d9ca2754218f7e5082a12c1f3284920961d38824a59f54c496752c9879a4b22ac7c5bd07f139f60fa8e7c9e2f16e478b5547807a417a285c0410a152ba62db8ae88b230f242c844078ba6101aaa2c03b2c2d544601f930aa89707cca25539983ea4e6298ec3c52639533612b94cc9beb01146fa550587525412a08c1ef2821524e0ff9492a6c70f9c9b148638422218a4a3c20d128d23ae3e088eaa7ab1f249ea54f98b6e5982a62c099297b))) (q (ReplayFast.packedGroup 6 0x587abc1c36f28295e0637b871eaeff14d44b5577dac061ffcaff577baa0e0402bbbc7bd29fd57c63dc835b2be2362abbac45f09095dc63e18776aedf05540b4575b88922baaba1c02908d55cee35e8e2cae6f1bdc27954b9875e522225ec4bd0a6502161a694b8810702140008082ae5b176c3d65717a6c206bab38c5ed17bd559610a82a4a7f707cc9fd4a57899e295c264546583e60f6aa0ec65528ca507414b551d8ac60f1432a9565052d370ea8380fe965719349fd4b29a5ba059a581c69b05c12bde10c814f02a65cb2575c06901212ace31084648ddb0dc46e141b9837606e437641c19126223c439887d03820cba0e5c73f03962cac55986cb15c31e443cd872295671cfc5598b0303960ddc5954ad58d9621d62ab877e83971cfc5598b0305621cfc5598b0303962ca20afc15f1b7e4b34b0b967083971edc39f8ad50c9e1d0457b83c10e564f54570970706d62b2c575822b0dce547443a887310ba24340e5931cae0f080c1f156f98db21dfa58fc6cd0efd2ace55983cf056d2ace39f8ad515662cac58ec79b161b1b2c7164ab38e7e1d0457b83c10e561eec58f8b0d0a6a25ac593848d0aaa2c7455996f907420f5a58fc73f06be2b2a586c7bb0e7e1d0457b83c10e565c1c586849109122c9c58e855d27a2195458f57078f761cfc3a08af707821e443959457164e123458e96f907ba07ac2c056f98caa158c58fc897111e2314485942b0dca1b9c2058b1f1b7e2baaa2bc7bb03ee4f4427e9456a83b231442f41418f7e50741eb413b8282001409d5271887649c2b75c3a3166d34362e4864699a72fc459d83a117f52e365c68cd307523432b68cb3918120ea45f74bc587462f12b5cd7372df15ab661d853b1689555e01a95569a6f170c69b4d938b76364aad2c03b2b495a963dc9706ad1b1edcb7556838df65ab24b3c20512cd50ae32a942aa95f00e4a574f17806e3c5ab36c6fd2d71596639f96a4ac3f1c0cb4156178bbe59b2030c58b00c1129e1f684a6aac70d34ab154958abe5252699c5631a6521661e28858a6df5ce49b754eb8db20c6aa41d77729d6520c68454eb86a60d7c662548386ae32d2435c04310d5507e128917ea81f096c12a90fea7c7466c1269148a7174c0c1fc519384aa096c880518fa30a09448994d63acb2358a81ed18104a244ba7d6cfad1679338e6838ce307422ec27d6cbf307422ff27c2d19304a2450269cc4cd1eee0c6268ec16103d1345e20d8dbe859f045c1674d11a31e094489e4cf980ce5d9a65cc1d90a5d2e4e47888a096eb1714a414a4fa32a09448a149c5a30e094489a488584a2467a3d5d07504a2422a3d4d03d04a240b2167c2b32e2e0b3a334c1ef126d19267b281a309c30974bb842cf8f3a1e54b6882a9110a1eac3ce87a90f2a185427082cf091619a49c38f90859f138432282a9110a12647c885a1059d13863148fad0552221415787a306960dd41b3938b1f0a0a0cbaf977529765cec29a857309c2293c3248cf71a1e13ec68c46498f3a19241df936107362dd44e281bd07a607bca758bbc949f19243d1896b1a72301467981f1172915ce9b0961689c30abc44286290c8a0dd41b3938b1f0a5dd424c87a329765cec29a975f069619242b98ff1254a507c00d940f09c2293c9f189c503de2ef22b9ccf90ae64f8c67b4a4f9a2e3462270c649286615cc5278d1d197234445c984e11d0153ae42c8b56a83f08043ce877526c2059c0f082832eb54f8e49b81ef126b17bc5df45738f7a24d42b9538b855217627dcc3a119c133a67dc8cb384ba5dba167c6670f460854bb385d91d0201bc16745d98bb209125bacb75074232ca617c6132716218a602c7bd27c619c24e2c93719d1221636c8884926f24dcba6488586361e743ca96d10f465d64a0f84992eea0a0c322834b055e221431489c5180a4ea4a079742980b1e743ca8c050a6a58b24e2c9c513be17b44ed4c058c921e8cbbc8c05297630ba602cc052c3e53aaa0fc79d0f2a5b447c2c2a90506122c08581192d961b643ce831906ce4d84b464c05a83e3e14ba09433180946be3038609235d5de65fd896b18215dde6108bfd06aa2fa27dbcfb704a23e8abb5cbfd12d630727ddd76b1f4e09447dd576b84ba5daabbac47f09315dce2eb847f0cd15b86b7296e0a7f724dc9fd561f83ee07c459c541fa83e587a49bc9372e8d568604f95a0a83f507cba08b44a83f5d04a0f8c029f733ee41288fa49ed309447b4577184ae4092bb7c25722011fae3f5821eaedb095c87d576b84ae440a7d6c6d91f595da6abd95c1a86a53da7d6c79d0f2a57027cbc31b06660c627c8d7691f5a3e4412a8f969f5b096c7d6576984be097412b90f2aecf17649934fad84a23eb2bb2c89d25661162bb1d0f704ae3e6a7d5c2511f555d8634286b8aebf5d7c7cc82511f5d5d7e12e825721e95d761af8cf0ae9f0e84ba74f8598062d141d08bf499f333e44b58d40985f3e14617575b86325a361cd968ca9d753ac61c57598d9a38b2babc5f30be235b2baac25704ba43ba99dc3fd00724cea9abc04326ad5d4e0208f80aea316fc112574f82ea5222ba6c7bf07b933a65de83a119d15d2e2e29520ae931b9c19657478f7e19c2442c79d0f2a2212ba2d45727a15d0e10c8e80ae831ef49f44d179a2e17b467b573f83ee1f042bd92f727ed5cf63668722ae77) (q (ReplayFast.packedGroup 6 0x201440b8e02812f21bc1718e411bd60f241e5809706fa3a9cab888a91df200f40cd8f0d1c423b2c701824d1d29066e04b837d1d4e22a4720803d07960f24ab88ef91282210440d95451c05025e72083c907960b14753957111523be401e80971c4218347018f0d1082206caa2409787960f241628ea72ae23be41f68e41115200f477a886f05c637ac1078d8d077a3b2c126821f1072210441f92ad100a2224133826d051a0a2c3088949045a0c9419187e9012e046c170869b1e1a0ee40cd81cd121e0f443ab83b487730ee405d83b30eae07cc9bd49499c8237ac765824d07920f2c5f142c5858a3904306803d0585183643782e31c82576411342c590de0b8c6f58839255a05bc4a4860d0b1a0b2416280110456099a306c8390c1a252695693710585183641c816f10de0b8c6f5858d0c1a184430482c5064e0f1c1e48bef1e1236341de89490cf62fda4a4c7bf28f521be4378e031c8237ac441c2512b2121be72083c907963a9cae195711df22534701486d9bd60f241e58b3704562db240bc03b033a03023fbc5bf119e5ac23ecc5d30bf11c6632a96a6870f182431a430da9420fea15ac21101321f620e4ce5f0aca15ac0e48499085e0c340e482b51e0e15942b5844b093e36c407b88170fed07262dc866b061a072428685f9123e210c1c3905e839307242b2856b085e5912186c30d070f010470f42b5870e19ac15a8db108821714022830d0a1a56a44264387839215942b5966a856b171402281c9061a143482f883b0fbe0ad42fc866b0aca15ac087849e856b10bc2198def1e3d07266ee803d061a0ad46d885670ad60e1c78381c91e6211942ca9574839316e46ee809b056a36c41c38f07007a083482f96630e323d7c0e4830b2a951c66420963b1e3e0fa470f81c90fd2017c00743879bba00f42e2905f10822294a8842b59bba0e1c7af85c3056a1c64798886d10dd220622083fe90df00f482f8839041a159c2b584652c6a18047a083ed0a1a20d2436c03d061921a6a5183fc8e330e1c7af85c31bba00f4186809b07d6205c01e820d20be20e438c87d8870f0e1c40bc5690ad6015402b96528ec3134caa743879bba205c79896311d3602641c38f07098a3d041f68760902f37741f5809b0ec31c6401e820d0fd2210442647198392387a1c3c03d0b8a11041869520861f170c43497608393048c09081c8861b09440078f5f056a387c1858fd30e1e3d3a15ac6870d0a072675d962f1e8107162e4956e8383012c06941b98b720974426945b2be905e61a882bb0e621ebc358886f10da2554187830d0ec201042d981b9110254141c48387038a05e430488830cda04e440b93010c6106e635887310f5e0aec1a8886f12aa1d843b185350dce25242d9886d061e1c641868041038206e44a8880905c60c743838873065a4ed412885d3038e050c0e48145110619b4b8f82b51cea0de49cb571f8a7a13f409c971f0bf10ad661b8c030406059c15a807702022b320dcc351057606e2437c86f10fa5c9a97bd77725ee5d32c02c6f709d9600e36786bf0b5d07ee0fd80cf03655fd60c597f4af8f011cbe356fb82aa4d4a5c9cb930a8152b6a56876291231d8c44896fab0030a0443f57ff8b8e191abfed7ed0b5e117429857fb831a1d2c1cc52b586ee4ad21edc95f11320f6a9a5c6f726955fe64909308afc30fcc2e397e08d2b1a5c34c869503c613c2bfbc377056d5fd60c3802eafe70dd40b557f186ea1c8a231c4b12d065384277879b0dfe076494785af08c614caba1d7430b5d5fbe0ed8532a8530634a1457ed8e861d1c2d757eb8962357abf4c5c30eba0c1cbb057e78b825442be5c5c12f955f9614c9616afc75ec40cf88b911e61502bded7bd2f915f8630c85aeafbf12c46a557dd850a3702bedc03f2f6222cc1ff57d9860e3102bebc03d128135de2b1855f013e184c22d4d758ac6157c2b0855d1aee106c6ba48efaf6a23bc29f57d58f965e02be9c7cd2f015f46958957d1e31246e46f891aaf9f01242238aeaaf8b5f1441c56199082238478085610aba5862be6c30b1e2d5ec62b1855f2f615f2e1ff93dd2f931a142af8561095114fe2af855d0a7d5f16342855f0ac25f12be3c0a7005d5f1646484a8af87157c2b086852f86100229fc7590a7d5f0e9ee84a8af834a9cbd657bf8ac2157428097ad2f7b232446c57bb89823d72bdcd5992f595ede46f88acaf6b158c2af860708a555f62b185612af95ece46f85008a17096c28557b181361152bd7c19f0a815eb62af8561024612aabd5c45511df4acc47757a9850a378abd3d2b12a9d5e9637b9364af47015c20957a185c65da2bcfc2851ec55e762e492a4858f1a44163579b8c0e116203fc03300fd5e66458884310995e5e3e69390af2b1d6c2dd862ea83b038ca0e4c2f842230ba9cac1f727295e4e1e586f90f59033631d80ccac1302c4b04407380e65e4abc6d78d06160bd48535067a0ca10cc83357938bbe10a2bc8c4371d5d5e3e37f84f2af1b41d417b9116aa7f518416d4fd38b8654fa7e8cfd31fa210c47e7540d8d421a743d646978d2e1a543d6494f83e61eec4a783dca7bf07cca064ed581c64f7a769ced51da607a2bc5c65504562562ba2c7c103ee5d12bc4c6f50de616bab88c63d2e211c863e586390de61af4390577b83e65deabc3c153040a0dbc0b4578586ce) (ReplayFast.packedGroup 6 0x4acc95689b3041a0a2443191bf05320a048cd906500be175401e809b094e1162238c3ef07e6498c4d9886f041a0fd493383f124ba3bfc78082e32e3201dc1f285a72b160aac15489cb13b625d423884730f7e570c0f98101139e17442dc880909be088448588390d1a20d22d3c3ef05c616848cd92350b4e46fc4e088392dfa087a4e0c3ef07e6498c1f8925d0b5600b4956929b26ba59ac1bd837d063a0b848ee45a787de0fc492e85a12336175402f83f324c626cc10683f524ce00ac2d38283050209fc9359065285216fcb58803d0136274c25388389367181c309971f24d520361f79149041a0fd493383f124ba3c041f282a705620abc2d095c3128a0dc49ea920910a2503c55089d71366276c4f38975139e277c79c864f101a137c47d952913815c661f783f11fe25c62b8fc283237d5c66b9c8a54ae030974ba556c18b8a417ab55c64f0c9a5a9e4f6958b14c15a8e2de863126060ff2b4fc7c32e795a164a2886eacd71754b8c5663813e184cbb256538f361de2437c02d004a00ac00e886eac8b076c0e981b0ac770364b1ac1f501fd135626a8516a9ab07d495fd4d50af1137648784d509ba4afc28b5631989a2de2b0ed3ab0af1585619d8248abef07d460255ef8c5219c2550d5ef15361ef455055ef8f6e1ee454c55e39f7633a43af975e87c707f41f14a45854e2912ae7c3f307ea5852ae1c3f107ea56a60aa84ee92cf1f1c4b3558b8cce0fc41f980f30909497e21d925ea8bf521ca18945e8f0303cc3c0556583f206c2a27c36f289d557e0fc94deaa8b0ebc4364b8790da2e1caaf55259a3650f466a525ba19a4504185925aaa4354841838b78aa43548484182f120dd548617783092241546e3b9876d0f5953ee1a394c18bb61c0c74454a386d63e2aa50c1892e0152462ed86f71d110ed6bc683b48c2b185430b87aca9135b64b5550ada1d641f417a90ac9a3f1dbc3b984ce99db1be4a864bc59a3e2f145c183af19d92f161d08bc4a8f31654ae754679e3e04c496653f985fe2dd29f4c7a30f2a1c9a9f0c5b90b6e16cc8a553c58e2245824a8c7cf12a14dfe1e680eb015e07a266dc3b119b54d6e3e495f6a597176c37b842ca56b156428e84cca543341427c8d00a53b1c3c8c24fd38e1e44ca7afc6992fc13d5608e943a9ea3568495088629e9f1dd4bff4f4b8f861de43cd8e2c9e8b09c415248a982ee22a27a0c1f10a7215e2639c35718e53ce60fa96a29e63054cb394f2ba78a04ea78fc7032d3d0ed61da914c8e9309e43a4839c9e1b0e9c15d94c129f652ca118c5d30461094e02a82529e135874aa7425384a6020277cd37f0bf13bd600f801701213b9e01985b325e9126e24d82b309313b6e310852308d53b4e23c80729d6b5ecc4564e97815611f42334ab38a462aca72bceb108f24a9400a80172b3e10a2710c01f002e4baa70bc81b0275384602b843909a657ba6ebc30b1e89321623795fc989b0bd4183830b21492de65bc82f3060a47625bcd0cf05da42ba5b5c1e103a602340b34b5b8df25e0a5a7d3f901f91d9e1d886b10ecd2d3631a929d26b925163e792b4915307c429c93492922145a3d0c25d2d091e669ad86dc845f08bc773424d898e1c7a117c8a9012e07540ee8e17045e1e6412681a1098e3d2a3ccc4c7036109365a78945049a1e841e4879903aa0f341e38b4d16ba2d6c2c0877d16ce18a432181f70f822da432793e896b722a404b84c7045d2d3e70b83051cad251611788a9012e131c70b824d079207540ee83c71e9606c40d0886d96b62e1c5cb8b78845f385c12683c907960f347aa83091cae01042e18945044e20e441f8843127221b47a8875b1b2632145078c77189a3ce4ab98eb502421a1c1be822e90db385c7aa8309128a0a1443649459cae385c7aa83091152025c3d087990e9e1dec4a284c11e7121b670b824d079207540ee83c716d6375a117c22f1d2d093670b8e5710da3ad4ab98f39169e3d2c77381a102460b8c6f581e303ce07540ee8041027e4b0440d883f12865fa47aa8e211da60934a8d4b4f969e3b9a4a2c68512892d3e76d886d1d6a55cc79c8f5505c6385c72b80411c2225024a2c5c30082251435c486d9cae0ae477a8f4b03aa3b9c77c8e9706fa0f240ee83cd1c2e06c40d0886d169d3be677c803d0502375a77cc3cd079256c479582831df23d42783c09b2c9d3be677382b905c6578c7a58ef586323b6e45484c7012d38ce07b82b69153395c4548eb50b8a0fdc70b82c3024238ca454d57311520fdc26648a987ee22a42e286a91c2e562c719ce331dcd3b2e0538e9c9d77010c94f4ea78ad2519a74dd46105c13a562cb86469d23133ca3c84cc8207061c25c852c81fb03f40de81029cbf1ed40bb853b2911390606d95249c3f036c9f08e788a3315e4a4885189c071ee49654def8e8a5b026eec741108d36c6327822b1b620a4a0bcc3a702f1372e0c1854f263e0a140d94db1ae3a0cb26c6c35f27a12db611580d90c9e2564a18810092a30db44a4c6f90e4d21be5228a41005d1d5e3da87bb1ae10b1e09382c68c2316e4110460d8f4633e41a343d18c3211aa1dec217050d0ee61d18cdc876b5e348f082f321b10c9601e82272ab202ea191c59308550b1610b9564845b36fcb0b961e833751f40d640979db621bc1718e41012e3a4414182811e12372c9e78ef51082))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc07e9291120222542bc83dd13ae0d7c54d48d58aa62242461c3af1cbd2246016802b003a3a72446c1ab289d16ae0fc81ad0b3307640b444e593ee0d3450c44dd8a0e536c1fd44d58f6a5dea24bc3bf078a29144f741a58c9a193c540958b13dd00b60d289db0ac200b415c83ef07ea29c427c84f714f629549d68a1d0de2257c538853507de0fc453f87b3092e29d42268489092a01dc530898101b607d4b0e449794e229fc3d982b9275a2874b5584970ab228440fc89ff05764ef451844978a6a0fbc1f983f528521534518899f2d865b1a0d2c5990aa2276c0d2849114fe124c4c08a752d561ec42a28a690e5e125c2b085350aa6267c0f68177292a137224bc0db01b25a9a0d2c9db005a154415c8a5509f6158429a85530a8a267c53d8a6914fe4eb40bb872f143a0f0c0a586f109aa260424b848f14ea2984b5587b1081a242c486878f1046223c4aa88d5118613949f6942b024e1a440de81a513d913560a583c30e5e05dc0f685ab14c2562c24689ed14ea193c06c87b109a916ae0f686f102960f0c39781770ac2036c2069495103e1fcc44b895d11ae231c41184e5285611dc093869113da1e140d2ca45075e59fc4f481a52626069c01d95628b330efc1e28a4513d912be1b88312805b14d42d585992b8612bc01689a50aae2a3c2a9854d15162a243d9872f111a2a3452f81f9035a4e840ec936103021aa436e8169011e28cc1a58371130621bc0fa83a3112122362ab83ef07ea133454786a91422281c2a68a8903f22514a27886f14420eb44ad402d895e00b44cf855714fd00b6257899311ce00b44d5888d09f226c2016c4af1326239c3a789d3274229ec369802d13fd239e29a88e7135613e44d88945287221ba473c53503f215345388a69274206b43d9872f0d5206043b18a31297e2552016ca110b5600b447382dd03f2513a54aca9b153a284450583ad2d09284636993a093a716ac2cc870709f22a740fc81ad274207640c086dd02d228dc1b883a310dd264e2a9899e911b0fbc1fa894510de0eb44c986d30999183e1b88850895f183c25789db14222a9c01f84fb07f6229c40e8a950e0e14d42a8854514fe29a43d781771119183e54a84af13b613ec550860f033a15444ff8a7f075e4e844e9886f06222142550c3b10aa229fa54ac4af13b613e4538488d8e5e16ac2cc93a114021aa436e876305c6257409e888d0246145a4edd5c314c9239e4e9830513b512be54a84af0aa2239c437894514f52a5625795c30aa2151453d8a7f14d24e8435486d313fe2514102886f289e28744adc34d12b528061f883f52186134c86344afab8614d41f983f5140212bc5458a892852152c5198a8f0e6254143d983a910fa25549d086a90ec512be50083f107ea29c427b84af1422183c54a84d3205e0c1480e4a95a0620c1480f460f87de0fd430784d320625da4831460f87de0fc48309769205d12be257819d09ee16ac01683ef07e20fcc1fa8a9509a6274c83b90d10b8a55fc17183ab05f20b7416f886f0c1e42d254ac4f7033a16ac01683ef07e60fd44e990d320f65da417183ab05f20b7416f886f216e183ea14836d152912be27b81f10a6a0fc41fa8aa101362a9c01f83fb113a228c95988c912721164bcd85850b1a183c25793d90d66494453d86cb14fd12be26984af0246430a553c3ef07e20fd491984d3245d28461f883f520b2134c82d48e7875e0eac5538a1110631b4c1ba831a89ab157c0e68831121e239c26a4a018a120644500855895430fc41f983f5247a134c9244a0187de0fd453d895f8d9613320d2c1ef02ee06924adc5351ffe27a44ad895f10e62264a59967f1516154c4d249e98e5e1ed43b149e7869a3ffa4edc3f107ea446c269911893a70fc41fa90ab09a642a24e7c4312ed1272e0ef87ac93831714b4049b3a5662274a88480d83020e52346c863255a5fe22d3c43324810f962e2951e804b0f942179719022e5c64012801d0121137e06d84df1402562c4f444a7860e0c14875447189221562228d545170d0f96253847107ca11422d0d2d30a5511461f7923529ee229c42188a126020fbc91a957b0b5600b42cc85a124ae169c36e90c905e60bfc8e9845123f5169e1fa924d07e6492c1f792350e9e597c92a877524a6573c94245a1928e432226fc0d901c625dc2458a00894b0fbc1fa84c888a30dbc16e43e5894e0fbc1f9845107ca498ca7b88a7108655ec18290de88a30fbc1fa926729ee229c421957b060a43921f2c4a708e227fc10685ab005a0f941f783f107e60fd417c830521aa4b1485c90db0b8a53dc16f82dd113a2294a1484f506664ac45348a65212212942ea964708a220ba253c4a72222137c89e83f322aa0fbc8a485a12066026c186881720f9168625382812221137e1f79149007e0a0481944a787e6455423885ab005a129c42a935d06f60b7c88e837d2279129e1f79149114a11ce2db83f888e311cc23884a7008641f2253d71908e6129c819810f07ea456423882e30056007483e812307f6229c40e8de1027d129e23983f522b211c4171803f20fa048c94f83fa88e75e84238c3ef101a4524171847108e620e425396fd044d129e1f785b9229111ce1f791490b720fbc1f992631366452410683f524ce0fc492e83e508e616848cd93e30baa482441a86850d2249b418891dc88e7) (ReplayFast.packedGroup 6 0x11c48b595832af5209e41389a694c3085410b90ef26ba43ea524c9a7042a4ab441c8a4908e24c5c413910094934ab441c8855100a4c5c10a821721de291c87b44718b3616a400d8d0d08e24a92523c03f2ab9288e2578a230ec9184e81b9035207e184c04f88532025288e1d78a40940328541d789949047270c1d7898e8ecb12bc1628765104608ac50047658432085c1ca8181072e1cac3f3839d142a288c3b289949047085487a821922e612bc500882305e64222500c219042e0e540c083970e560e744e189d1131e1d960f7853b1cbe277c3b24823895e0e7410c8217072e1cac1ca8181039e1e4441189991322269c1a98827130e25763548318904f14d429b85811351208e10b8219072e1cac2578823104e29040f78764904f0e7429d8a669047086410b8395039e0e5c3c8839d104614d429e853b0b022a42411c4af073a086410b83950c520a1c05a8171104629243da94b8904708542578219042e0e5487a8629050e209c12d8822904f02d40b881a712ba04349b04823816a397c10b8219072a07640b883970e561e6c413882310e62394a7e8517148e128c27849e3857645ca3f3c219042a085c1cb83950f361f9a4efc629016a0a1a257c2b10b5a166c4a284af14ca1b7450089e313ba26dc3588a6113bd28062cd85ad0dba29c45008aa50bde2a8a500c2c504320854a908a4f0d6231345008a2a94e32834534c5ef194d299610c82152945280611590f48047008c00d8a0094c3086410b83a7076226fc406898e94bf5c3414349eb93aa0b1410c82150456528c51242c593d60aa41624a5586262952257c219095d28ce10c83731465296e1b38219042a3e2a52cc2ab093d29564db835313e129160aa9736946f0dd452843bd8d961c92162c3bd13d60b1424f82ab13d528ce36983149463036cbbd4a2793520e8451a497d92fa25ec1d089709443460c1289130943f07ccba64a1da82e0a921dec9eb05560ef2505c07d13610ef650583bc89c313847b48f669417166c2d489670c8d0ef615483bd2e1a154c0ff81b103b6282a50cc1f3165528461d19464858b03cc33382c494170b143ca93e6940f1e4c9c84a01892202424ffc643050e0accb8649f78e7e1dea4f7c21906960c4a4f6c1172ebd279e3ea92bc93bf08645bc914293b746548a1824f1fd50e760c6839c93af086410b93a893a7198415249b18f765dea399c7cd0e665e5a4d5c15504060ddc0b444a5894a54024d2c6671479267e12b825d21fd266e2e985b904a217ea3a4c0430e91262e37a85e08e93589c1ff40e98e9203c407481e103a6076c244898b26a5264e64b896b190d263602480909317024402381ac930f1ed47e383d68e9307843a484812e6d26163e0977a9307034c023944892b70eb45da474992b6122424687490cb603c4074856b282e024400c80491302164438d84969303156452b49798a7a25aa4adc4890e92196c3e580f101d2079c0f081d30ad6256c3d6871b0de6059c0488019009256524adc79b161a256a4afc25721f9256e2b581e70f96196c244874901e203a40f081d30cf6256c34b874d0c46059c0488047050d256e3cd871e8e9300744ad87490f361d1c1b780f30cb61f2c07882430e3e257cc0149758752324a4afc4810bc11d2623e895b12be196c3e580f306de0ddc1ba834b01d2079c0f081d303b603542b585310a661eb429a81b70e361234260816700ee19ec00e85cd2f12189c3a4826112ea25dc4bc810110124a44997887d120222544c095250af2532c3c2829518b1260622883d492f325dc4bc896b16422b8c5978aed2a4e2be24bccb0516122bcc4128ada92ef07c40f781ed160925d64368ab112ea07d40f98b9092eb0404405929110e622541ea8b3916a22e3c5ae802b16dd257e0ed873f0a9614c21cec219042e1d2c1ce495b81d2256a4aec1ef03da25f24add70d042e239e33d828691af10cc21d8fdc91ab17041ff489186ee0f8a446c43320951f7694887dc90f353d4a7e486f8f961c7a3eec89507a9139647c943112b1137e43c883a894b4a4c47c44978e824e7224ac28129b90fd63cd877a87e71f7404043f186aa4f421f7c1f72be10696464893b2ec100b60fa93aa804b0b2c189401d803a0092015c34f2d9d007625295c311aa007452c8a5f14ca00b41f8802b14b62844505894510de224444685570a9a4e845138a9d152a2a4c354895b154e280421882f3226d00ae46a95c3003a297c532802d09ee2844b428535079e50e44b5899b111a139200ec8d507de00b424a95c314ca2a6400e8a9b0bde239a00ec02b003a275c089898701a6069424b856107e60fd40d4888d128a289c43786f10f7e07cc1a983dd1126223c439890b29661cac15c960107322a4c39c8a3687df125453a802d016a14d41f783f111ae113403b808f252a137a46bc113016a14d4015801d01a622344a2886f03ee25ac9a4834b120e05ac44c8077252a25d4499897889bf2354ae1895f14c9125646a802b005a007424a80d30aae0ac4437895d0a6a5ce403b93a10d52153405a848911ae1c1c4468a1112ee137c5408a9501b6508a26fc1f30af203ec48380db09be22645428a1f069a54aa4bbc987131a25dc4c289e712f1235e46a95c314ca00b405a853511ae257e4c384f9131525763e087b51539239e46a95c314ca275c27c89de91af)) (q (ReplayFast.packedGroup 6 0x270a014c1bb1482194410c8215073e00a41a58f8b03fb0d2c10c8a54805325fc1628147042e00a49e88897101e512c05a88e6805319441cf897f058a0e740a38217005207f41158643050e02d4a25820b83e62024948932f112a25643c283dc83fb0b1406c80df073a28944f886430aaa124458f8a17141628aa014c1470ca20e7c4bf80df073a00a42d4820b03fe155424684692cb207f40b881b084170e743e280df0c864c7c0fe817b152107f610c82151e3e12bc0f982c501b20e741e282170c860a1c05a81fd1412208410c821502860d9c1a041fd858a036406f839d078a086410a855528d65b5441041bb8562051e1c281470432085c1ce93a9147226fc2f789451475051e1ce80df070a1f2437683850a36051c4ec81bb14ca28a20ddc2c50432085415d822b21e20c148424147870a051c4b985ef128a26220a3c0df073a0e140fe87c91b96146c0a38a651435051e00e82c501b216b42d1859b0b525d0c1ce80df07c60d2c15d87650376271c15d82c5078a08641058215042e08ac98e8e6f22ce43c48bb885b10be0994131837f043a086c1f58873039a0cb40a381450dde1bac9c041bb858a03641ce80df07c60d2c0dd877b04564c74b8e832a8ef725144ee47658dce1dec3b2855f0bde27423bdc2c50e720e046d889d08ecb1b9c3db82c50c9e0f14489887710c24a8c4e3451b941a0e144db83f18bde0ca64a28ca6840f259c1ce40df858a0a2406f876506520ada06fc39d040e037a1c2c2c505120ada194c39d289a037a147c2ed2109037e10c8217073a4ea406f828f065228d44d189a886530e14147876501be086410b839d275228e44d683a506510e161c28867051d0e163de82c50c9e25c414783cf01be18a460288e9133a068c9b5428f94821d9414780df104e086410b839d27520b141e28a270aba1f041c282870c520fc44cb89ad07020e7c327899128f61b7c3739759135d0fc61d08a2e870b037c1c283a10ca10e1608980df0432085c1ce93a9132e0e7c4c882c50eca26b43278a27016a0a3c4be82850a3639f41f88535163e26ba1c1c897101e512a147c0df0432085c1ce93a9051e0e0c1588a15133228b41d28a5b13e90e0e14780df0432085c1ce93a907060e144b7897c870b0b141448e328707037c10c8217073a4ea45328a1327aa2682190c5352df10a3e10b839d01be08649d4828f132e26541cf8a5b13210a3e10b839d01be08649d483a10756284c52d89f281bf1dec50d865114da25c42ae8827073a0b141e28219042a085c4c7917307060aec06f864f0caa0a3c1c283cf27ee225c0e6832122f627fc1628289141a2a0c1ba89d9056e2a7c24585f314b90e161ce8765149a0ca69ea8a0c81bf086410a898f22e60aec413838507060b1453689710aba0f1406f89a7052e217c19481cd0f72252c19082b122f628dc4fa432990be21740e683290f1d269e16280d911d125be1578a4091d32904157897e81bf086410a898f22e60afc41382c504c629b401482170036269c06c80df11d2085487a820b050a40ec01e896f2815269e9fb9331052d263e162897b8456271a4b8c1f703ea07c44cc82af12e1252e3e087b90f7a293454f8a3314191dee536877b0432085c1ce93a9145e05d44ce477b94ca29043bd93f7111e1f042ae8215104e0b14145821922e60a3c10b839d27520f14517838512161b7c476c15306911dee2ae8a650432085478f839d058a0f1452081f727ee224c44b894b039a050c1a0834906961e4c3cd86f9287214d43bd86a914c6362c53c4827904e0ac4413839d058a23b44c789d513b20abc32787bd12e64d3442f932f120624b49e98f410ce214d44e886290e7e211a476c8270432085c1ce93a911da28d44d4897b13470e949ea8a0892f7085410b89eb22d123b64138219042e0e749d482c5055e268c51c897b0c9e1ef49a6932f125a57bc47649a3873a0b1410c8215042e25149ea8a6514e2268c11582bb22cd268e51585ef145126864ca83a513e123b64138867855e085c52f48279482085c1ce89ff0ca2209c1d0898f073e26440148217003626b4433862911d33a741434867858a193c4d481f7126e0d4c52d8994904f085c885821522d209444e3482385ea55023b2c21713fe0e72328c219042e0e749d48a2e8a3722544988897101e0b1410b974713be512a257c5610abe2a1a1cec39d0eca12bc1628a7d145e2904328897f0f6a284444b880f0a3601dc47c476585661d923f3c25120551d9625782c50512166c2d48217056e191c08982868ca329f41d18a2e8c274644128913e8b0b060cab2402380465d7a28dc2152ebe271a1cec39d14f911c6812819d20d50e7610c8217072a06043f384af058a1d944118a010456288c4cc835308e2086410b8397072a060425789990f6a146c1ce89a70fce28040ec81cf02e21e44395879b104e145c251858507ba224c43994fd09e2268a2c2c1f3022625c228dc2c511d223b442e88991daa4f441ee89a1135207cc247897088e300742578219042e0e540c0876510461f9c5008a23058a0e7411581cf02e20e5c3c8872b06f616b42cd85a90b460a1cba18219042a085c2388613204911c64cc83ad058a269c10c8215042e2924530803d08e245b48bb809926e216143288867064a146c4ac886111d911c601e8215042e4d7404d882722de) (q (ReplayFast.packedGroup 6 0x27ac72a49fbaa7a24a24f7ce17108127aeb178e34939b009c25f49c18bda17c45a4479f939a2e9a2adc5b700864c2a1eccebb25a9077e4e085c5286a5a4a042c0850f3e1e5c29a877d0c86564a042c0850a6a075c0ef8567036227aa0d9c22916b5021629a879f0aca075c0ef808519c20f644f7849503650f663cf879703be4de4141877c810b15944fd8ca3010a2c545048d6907b231941558c1d0bde359a1ecc5690aca355c4fd8ca3010a2c545048d690dca159c6af8739078215ac6a6855b0caa28041588d05073e07cc1ad87bb2a460f62042c5650ace357c39c856b1a9a15a46ab81e50f4a0acc15482af1ace31946828c1d0c9a038c1cf87bf06b202149aa8cc1111e4cbc43e829729864b82504c5650ad603dc5048a5918c928262b2856b1a9a27ec651865514020ac46828c1d073e0d64759822904562d6c6604a0181ee15942b5849e93ff0aac63249fb8a6a075c0ef89fb036227ba4fdc79f0f2e58b24fad6f7171527ce60d8539167927c668185371a1527be2b2856713db27ac6b58d5f0a762eba4f5c9eb176a14dc5d649eb8a7214f46b249af935e32a24f1cf49061639524eec9dd1c5237a417a8df893bb2c0476182f31cd1270e02b89c293b31a1434389d59dfa58bc75549d1868e0d241b382de897b3a9425e49cdade22e224e5c0ad02c634724e3c08f2fe51b0636886c10b5d270e26981230a02236495888c92b3926feb3194f6937b21fc170413d827a056427749b7836e50a24d7d6d31945200644a89310f625104400952c935b389442649a983f21664a0149a780ee05aa496c0d90df5051e0f68146902307d406c87bd0c9e231c45f8861102223ec496934d052e040407f97772a5a015401986090b66110c12b86352b56249a4d1c4b109dd2006316864f03ea03643de855d078a225c4478903101e4cbcbbb8579020203fc9a682970ea600cc22182570132174c485870b10012686102816693331a540b3406d80e201b24cbc7bd27fd26569fa9352932307e49ac81ac931f0cec3824989a2860bdc88a497f81e200ba36bc01d04f21b5c2d7497d83f207640d680c501961a522c2c54d0b0914660bb81f10a311bee0fa93be827b13b46df86fb05b90006000800d027925ee15595b092e716fc45388a110864c04abd838705c61d3ca3c45ff8a8a16040e894d08bfb17fc2c185fc92e300d404045d78bae5cb225dc4bb0d3604ca00ec01d2e2125be00e980292970074be34937803a5ff2474c01d2fd9118e00e846291a30074bfa419b803a066a433c01d28f91c8600e872090bb0074bc440cd803a033242cc01d2e5520b600e9480904f007474040e5803a03923f8c01d2a2d021e00e80868117007404542cd803a0b323bdc01d26e9031e00e80c68c73007431c4765803a4e9a13ec01d04f91bbe00e93328ddb007499446a1803a4a3234ac01d2515194600e928e805f007401745af803a16ba2d4c6a10a3e12fa2d1c0411045166e10588f88aab19ac984454f822e059a28dc25120e1142ebaa8fab1f2512f66f582551c6d12be37b860a88a3094481c43e383ba272a0ddc59703750f4e0f983dc873b1ed45084385879e11421bfc5690d290cae39f9724864f07dc97b431f81b64f7a0a0c2050281099602296c084c71f04b8942078b72142a0fec0a70381061e0c384bc837f1bccb9d41bd888a395a077c01d05120b1407740618b12018207dc1f501f506ee2cf96ba828f14ec4164141ae1e1fc206fc561296d00a61cf8b968047037c014839d058a085c159864305620a1c05a802312fe29043e094248047037c1598029042a29b401189c681bf06fc0de865101be0e7416283c50432085410b8141019e06ec14396590c52081c4e189d9137a274432787bf1e3e07f42af8739139a051c4ee4207805206f410a89ec83fb037c1ce8219042a1be41a485572511050632882c5040e098c0de80f70052037c0c88219042a033c0a0822b22e643d481d82bb0b720c920a0c0df037a033c10b82870c520c740df8029058a270c4ec864f02820d340fe4207837e06f4328802901be0e7416283c50432085410b9169234e3a3c1158327063e270c4ec93550376193c3df888f2cb2242c39c89d0837f0abc0dec1bf073a037c1c283e30ca200a41628219042a27641b88a0d040e06f4514420794ca0e120dfc38514ca286c06f839d070a1f24376839d01be06fc4db85ef1122329a0dfc65100520b1410c8215057625ec8b941bd8456278a0a3c6e528f500a60a380df0052033c1ce8217050e18a415980f704324ea41628a2f11d229cc1cf864f126e27bc4fd41bb803a0e7406f85ad0b3616a42d192832e86153c0fd4147858a00a415782b3028e29340dd81bd01be033c10b82870c5208540df87bd10b228545ad85ef14a106fe01482af040e292a0a3c2c503ee051c32781be828f037c01480cf05660e740a38a96837f0f4c0de81bb01be00a4067839d042e0a1c314821927520b1442c88d1037a0b14ba3892d265e0a541e981f7037e0f1410c8215146a28941c0815306921b7ca3d41bb81be00a4067839d042e0a1c31482b3055e08649d482c513b226fc4e1864f073e26dc4f7893703ee27540a3c555036900a61ce82c50432085c0a3865112fe00a40dd81f3073e190c14389b7016a512c948889506260d2c1ba83dd0f7627720ddc0290376) (ReplayFast.packedGroup 6 0x56a81fcca32866322281ccbfd183a305c9788bcc9dff0f241c68efea06f172c9524c73983a5cfc5fe406d80da329c1af8c72987f2fb46048355187d40d66948d2f173214f47e3cd29287233c27d5c5a909993e4e3e287789f171a5c39183189ed32a441da843f1ff53d9e37e94269eb307840e981689e93189c2d74f3d896a13ba6c2c7b90f5e3612795c0a709093a3634b87ad099914361e483250a1a3a32781c79b1e053c6e27787049e23217438f4f038c4e1bf277fc1e902522a7a77ec5e10b5d3bce34b94ce9ddf195c7194ee9801e10aa76fc0bf004e03d2761ca7104853aee37e83248ca707d43294eb786ce509a755c56504913a9619d8324827b06dc09e4e9b826600ba746c7450b5d3a0675386ff0b5d39fe29e8b609cdf0ed421e8a91a15a2a44b5a91609cd310f421b90609cbf10f421b91449cb710842f04e0b9c16020272bc489275d3956387904e9c97175c2144e459c8a11042198f829c8b3e0421d90d08dfb1c0437e85ae9c7f1a540f44e3591a214c2332c289058a19943308e3392de58aa714c6210649389626387249c371c6c38e83249c2b449421991269c1f4524219914e9c0f3e8c220914889d701c42754e01815203d26fed1f3087a47ea6f9cdf30e221c5c92b4d8b887a10dc91748d791ae362c9174df9adae41926f9d2010e1e47ea6f4cdb10f365a7a6f0c5dd2c29372e1148deb0e460cfc30a85ae9b631b34603c7c30ef1300660384f91801369e0d581a903d12906aab8749114e00345204da385fe552a6c5c4411fbd3476900830b216134362e8840e992f1724ab64c9385ae16ba62cc485093d103e2db840e980b11047cc4b9782c6058441b4b8f82c605840f443038606450a5c3c60b0e4a171c42e4b7990ce07a25a8c1770e5e52b25a6c1db03c204ca5a1c6ed0eed2cbe34a92fc9657219c0d84b2196022102584c8e90a552c0601d881b100a4f6a57cc5c3008239fa579c03d2c052bb6bdb84fe954f237c27f4aa58c0e59e2551c38d050d2a861859256953f1c8c16e4a9d8ebe18ca54dc6d915330ac41bc4a978c122d32540ca81063d2a56474853087270e4c13f4a938e7e063a0f2c09b03c92a46856830b05e647b2547d029225e067c8384a8d8a7a14dc5cf4a8b825600ba544c189150f06140174a8589ee3232275c4eb29312a0e057846a95030d4c115820a94ff0f2c0a981e881cf080407381e8931358c44c4907294fb11743a397ef090929ee2a294d10f26160253cc2052edd29d63bd8a7381de0a92538c06f00d607a2533c2a90485299609886a52b0d298e2da929682af540c0ab84be94c317049e34a5f86165da2234c46908ce18842974a5d8dee1c9a525c18903d1289622484f2942b16fc110406d97ca2f44653835517a9003e007806c8baf003c2eb49cb801e272a508c00f2a7d27ae007937e93b3003ca444615801e18524eac00f2abd258e007951a927b003c74d48c1801e3a3241bc00f2db11eb6007940c8d2f003c34b47a5801e4f923cbc00f2f25164600785908e47003ca3046b7801e537a095c00f025515ae00794628ad3003c9c24567801e258a2b2c00f270d144600792ce8a1b003c96d4325801e1eb20f4c00f03d102fe007940d017d075e42e8722823f047c0c9813e8393167c34e8085a8260d22007c00f010a10bc0eb83f70ad615a4ad789092cca3c6a042c00f1c36003c04281c9064a3cf20e4c1d707ee525a042c50d03ae159c04281c909864f0c79e450d83ae171472d432583ae02140e484c32c5e3d645128eb6801f20dc0eb851108620c94269800f0ace1434734870f13d514360eb85110862292a007c0850392130c007850d1ca91446ad78dfd03ae10f42888e4b0a1b075c2b3825116e90c9641b81d70b6e1434218856715d24e8c6f9889c83af075cad785650ad6112cb2a41d783ae3c0a164c19d064907969e7803d2ad1075e50888c11e221c3c0f281d702d223042b387970f4a0b2438f8ca68593230426684a313aa381c1a5893d142a3c444ec856703ca075ca99837119f60b2435b85c31c890b260908567010a24ec4a1816f10360b2409d83a1272928562b387970aca1e946a197f1192d24f64608f110b6a1c3c4ec85670d6e24f43ef8a150cd656bc2b2856b011e127a460c0850392130c4608efd0ace39147038123008250ec960883f001e094410f49eb93d64d5a52dc83b0fbe579a52cc6910591295614c828694a300dca2e4a4d8b6e4f0a525c5672ed128962e08a2494930d7cb984a418ffa25c251dc6852b4d28e6008881693c704844f14a37806e093c7074a359b7a2772508c42f087a2842514d6070bf5159e2b38da71452003c2b382511dd2230476f8a33887a5d2a2b3ca292b5e003c2b38085039215a42b58e55106e396c2638e45008610f42db83ff113a4ac44ee96411c9528be21f974a945328a47348eef060a38a2516c43f2e0128a65148e3f06163802515c03700aa093c0404a29860e0c246f44a27807e0ffa2b3c0850392128c2618566943710dc50d4a2585ee4eda511c3011881205640a943a9437134c4ee95992a91285eaf28f06942b1434b054a1385662632508d6650ad215ac7818ef3088624246d14a0d8a6e2d0a505c0431e55282615282b694030944ba549e3808604fc9a883fa93bb134c49145678ace15a44ee8f7713c638524f5c6850d0e)))) (q (q (ReplayFast.packedGroup 6 0x1ea43d58817013609448cc55239a0a33841d18d6a9b3716e412885d31b35547e3bd82a49dfb1dec15282750dfa3bf2a8ec79d0549274e2ce938913a5256e4ad8c8916c20ebc654551b8e9a386a28ac8e50a29545e1be8bd2a7db18f49f64989aa4226224adc95b1a160ec45c5495b8756256aa80d7311729278e815911520e644d44f1913ea46348c486092372366415c431819f16022152a6fd01b044d530e9a785d6a97f1dbc3b48ebaa9730a9433396eea96f5ffc3eb8614a95b3eac192451582ee1452947c1d9251d1486267852109994f06182957a9e071e8c781529f8b264f0272fc129253d396e72d86ec9c1f397c70749498f9a2522a51c6f90e3d5266a05970493c7067c4f14a298b7228a2714c6151c51525e5ea974517b95256a009318a91313342678e910a3a58caa40ccd70d362f96096812917ca0b6a64ccca729022f5c2f78c98a90317ccb3853afa75e5d5c60f85ed1841148629084bea8fb1874235547b9e9e1dd4a3c5387899e154474a93868473174c11c4fb78f923eda714c6cb2ffd187630e8e28a8c751e4bff5461933651362dc9606a86b1e5c7554bc3837e1dec5e1461f8c46187c70d54318616554aa0dc5932ba94dae38e936aa81b154c0da540b886e10f4901501b808a406a9ffc4792b3e58429fbc7cd0e3d3aee1e58ebaa7eb06fc00e53ed8c8a2f0a9f2c7cd093d41a6834819d21d14f8e31e86fd059e258a9efc38d2bc20b829edc7012825437e01f90dea03700f4020901aa7b3060492853c78f361e4438f53bfac125fecad8493f900624fa667c3af199d477601197e10f02127a5e1c7c323b92d1e10b81312ae209dc01749c193822f0c2f98b46a75f302c69685ef1a554eae5d88d071ace15dc6b753a7976217bc5d953a19ae234241d78bb2a7172ec46b783af1a0d3a562d28e94a70f133c2668545097d4e162f78b18a70317bc5c2537f99ca4dd667185ef1f59459e3039166a6e3445c83a82ef226940ce810803b20654dae38d861512dd4d5e2668319026226f425f528f83a206b2520c43f14810b2618282c894a3097452845198a7214624e8c15313a1066e011819a8a231e4c288411f8076047a0e4c6a5039136162df8386837716940dd47458e8a4a3a53ec7b71b09197e32f8a7c89b31a6c26c51018d4644023a1c44b192d061e3a18186a6a3008c2d7456584521592999c5dd064921a601c8868a663186474853298c125a8a346c5bd0d19380e1e18e028ecf1ebc3b34c2f87d630ba0afc70302bd4c7e0fc9716905b086441642cdad920b32989cc5717fa08ac65a52f7860a0c1c85f4c79830a31e2978c1f9273e2cba970c87f1eed1d960118764a5b755c426649cba5423422054c0a9139532b626684cf0a9a12fa5e0cbc1195a0eb41d78b66a5a7342c29e8b8aa59f4b3c969835b12fa3082969cbfd06ba3422967cbd912fa3222962d6e3172932b664783b117212f065e08d1b075632b2960c341068e086437e4a958a66130454a462fa60618ba957cc1d2c962ff263cc02318f20e6a951d0fd03d14a7e09681e8a52f4474608939517f54a3e1698396a51b34243588d0a9d0b580ca34931499032cec60a83af17f52dbe5ca835716dd2fe65fc928c97032e046408c8f074a3352640ce85075632025c0cb911d0a2e025fcd6d1075e0e845fc528d96965bac59c528b85a20e52942d2c51e93432489e82f323a5336ebc88a9099270b0c7c54c7984f2324c1cc497592ea31e2014c02919b53a9e7538fe699bf0e8466f47658eca3d22936c32b031d499e68492558be633c2630cc61045632fa928c0ad04fd492e264812b14ad3eae7d584ce99372d7c64383af1935490e28f84cc9d4f44fc0dc92428c7f1bdca8646398c7e1f1431c86ed1d4d3a0674083249f271d047c940e79e62080453880e7264d49263e2877ca47b5884722830511ad144610a879b0dfa14428eec85d1e221da41924467815e119a065c0c5019600ba8d3d2b5099d45f60f783dc9f271b647c9497d86b20d7c653408b92fa0434045948ea2f706fc3658b0d0f361bd431c8f9292fb25f49a951778e823e4a7dbc73f064937a63ce877c8e431c846f4499f933e3eda8b7cf992ed23f728b5d16b22db096c12f8f98a2d7448c12e8fd6a237446c891825521e9446e12d911a87af1eec1eb5169886e3f7a6cfcdeb1b3e093c71d51678b7a4e2c3185161aad6089a390c7210dea5a7a8aac7030b2139ae7359154a2b308a412285659bd615928aad41b0ec944be2eb8ee880e301c40b34eef8cb23bba88ecc15182214f459d511b84a245ea88cc8d10a59444689f825d1fcd44061c8812d05c143fe1cd8185153e0e5a350c3cb0d4200bc0f4812d069143f64688a8281c7038ca8e50fbab92087a877c22b1da93ade1658eb697eb300c61c8bf5168a1eecba750e58a7234a2830cc0b20c2316a85bcd25216e34b286fc04320213cf637f85e082b3056479e4e5b8dfe396a86dd17d04a24492869c25504b643da228c4512051197632e8cf8a16f13e46944be5879207a2036cbe500d942b63659770a1572d2459a8355167101c60388155085942a612b85d3255e5332832c12b0999103e02285d304a2103a831d76d1f3d1f9e3f3903a88db02bc468846ca0c308ac65e505b8d2a05a282ccc0b19e20d4c5ad8cbca09734b4bae8c0a82b70f2c2d786fd0e46) (q (ReplayFast.packedGroup 6 0x3ea412b910481d73ea41788f94810b008c1418085020e171c0b08967022a130cab78f4f07b251ec1b3860f0622045c15b969313a612740ed806301d62dac74d43d986de25141ba96c1022e0ada08ac08512ce058c08385c705060a14bcb85810f3239d43ca82e306ce0c4408b82b7022a55bc1ec4115836a10bca0d956f2712409a083c085050605840b18967099a506c74a811506ce183c9ab8319096a26940838a4a934b4e2415b95c9093a0234044827d061b03bca8e4115810a0a0c08a830d022e133c4b3941b0a8a133477a82b726620f641b789a5131232624d2c36f1cf60cdc7bb95c91a890f66b49849c861b04541b5894503935a8c64c4115899a058c0b0808d0112023c0e482b7022a0dbc1868989220d0c360118283050a5cd473d931901de00bc4d294a0822b0724217808512ce133ca0d85450aa60a141bc848727125a8c4888449148a4e1c08d895b022a2f620e4c36b128a5a8c8834115949e27144f583d920e503962db8a26810f5b2c7c54085861a46d41b383cb00460aa408a810702c20dbc07280870b8e07243ba947910324a7c37e80848393171c1e587992496347c88f8dbe810f29fc1e59065099a021c0e4818902be1482918c5c70c7a1fc4a5f51b5861a0f2c011816102c60dac15b84a1093e02340448449254546661289188a23f1b0c3b485d700390c3608b830d20ff10bc250430d822e0c32525c02306321334b9a81bb2ae60b845258086861b0c341b884a1056e058c0b08023011a0224224968ca04f0a2415281db072a409ca9289e2a04f5da49188bf90b7246624f5d769110a27142e19198861b008c141828502c2058cb5d96c1056e54bc1e389450942127ca3d808d011227ac26481b7220e5ad4813937107f6229c403830d20565a248da430dad6a4dc41fd88a7100e41fc177830d0342447a813d6ab204d5b061e682a706f21c74b5356bb82c6058401196a30942023404484492d1a0adc4a29107994e2f642f78ca4a04f441c81356ab860a5aaa8dad55d0182026c8da507fa0f241fc80856b5a036437c9b8510785e6473c5009172a04f42248398a0121810c3618282ef26e2409c1869106a0ff3c1c83f56ab85da421450090a6ad4f1c6c71456a3899a06dc4c4430d861a55723d3c79b0f461e9c7404a838c322a0a5f2cbe505b95a4eae48beb0f015a361e6849f25471e044f5c61908fa4a8a4d2c619259227ac4d25689a27e41cc0cf902aad0b58ac54f8988a06b550481a568181620e3c13f567185963adc3cd83969f7334147dc8baeacd318849925595835606a44ec5297ace218c2549c2450aca1d041148deb048a090c7618565003e0084549526197a62ccc1d08bd4a15759a4220843b24c1233e30388ce8a6723a42994b6f96de42aa897c1db03ce44ba77cc0550ba63be25bbcc81252d2dbe5b7835f06a62ddaa61d4c3003e0084aca49919ad213ec6ab456b8e72146213cc56b04f23a8a0b2c16513215986376877880eb1a5403a54538dfa505281fc535207d3b1eb30863282cb0344064869502c93a867508ec69d4715aca294425884a109c2ce8ea29bf337e4221843d1ed9573e37a95ceacff11f40f44ea19c6e0bb47505679ad1248b43ae92288e9b0e3c3a655ef8dea57ba795c0a11e552aae5559721155d326ea9e8c9aace72b0455483af15a159c698183feaccb117c0175663815607a2b2cc79b0bc135fe29d8d7e941b14f45064b878c762e1ab2ac2ab2c2d570e36186d50b5d13a626684e92b85521e560939515992f3eb1a948701b22f3a1c1c38307a5592e220974aac8330745fe8b3d183614e44b55633906e034ab17c0230dda4e72607cc0f16762fec4618c14919f16fc4678226ac5b5874069427984f216bab13cbd917e62cf4611882518395876053827b0c4d18be2de862f07fd5796af28bfb17ae0d6c6095615a4125d2c896476580460f24286879b0eca1c8c1cb4cd9ae623362ad5c0212b55137e2638e7486c70d8c26f82248e9b188c3a655d580e65752b05ce5f05b9581e9b796069fdb110c7f65607ab5e1132b00cee909091f4e10187d3264557c60aa8dbf2f1e0922af7c79b0de61d921a8cc1317ce0d445eb4bdb97b6329c27c8bdcabcb25f467d835d190d5786896976924115756b0f842525ba176c1a355c98cce5722ae7c6f70855453e7d1843b229d572607982a4a8a7514c2d755c3899a133c27397329caf395c22655af864a175c38255ab803e063c538559f92c6133aacec1db0549566672f82e0ab2b063c00754f391462a9e3878aa68d7755c426546b58d76161c35a5055a9e64cac73c4e559caa4152ac9c6e32b174b345f584ed09de1774b3955838df2182a0aec22d0486585c122815d2f1d55fe3279740aad304b41cd4d1d9a3a448aab1ce5f05bd557e0db84ca99df0e941d88ceeaa4b2fe45e2cbc52a4a17bc66c5501ae9a0f74b468d829a43149c2654cd9aa0233641d48d20aa7b54f467e83b11711479e090812323cd477633d941b23ba0adaaacc2f3239d555eb0489d2aa8b18dc143519ba4ba591c8cd4233a53608ca8f5d1eb21d20bcc8ae551b8e3a1a5ca8d5149a33609448a455419a5e33c41d78b98aa7f339c68583a1176954f61d683ab174d530ea61842a99eb33f467b853719e9549e55183189a3733541d38d1aaa4b2fe45e285ef2e614666bb494df2ab2) (ReplayFast.packedGroup 6 0x1bf447641c98aae06d2075c1db03a606b2072c1b70999022e43f896508d502160758371059e022c0758e75283615141f092bd07be0a0c04280e5236a10bc011828503921c1c9b5836d2f024f1cb1590ff1422530cb108ff121563f446fa8823087e10e48ed41c9859e022c07280eb1d2a533c217948b039103ae0458285281a0b3c74a941b050602140458023050a03acbf0804d040a4a8a075c669010a022c07584ce87230cd419b839107c607a23cfd36b299d19a6167808501ca256cb7042f58f3e337c17a8cce81d7151410294491a710396072808b059e03ac3e6950b0cd21b4cb5383c7079200a2334c08b01d60394167828306ea1f3438f86f92c564f1ca9b950b21fe251401440eb850a02140758283059e022c0729463009a0c44a0685c700465ffcab792b70cd215fc95146699cea549217ac37b07521e7a075c0eb06e2022c04282cf01ca03ac142940d06965504a0682e30c52121c22682f52742221460b938b0c9a19a217acf9717d503ae0758bd9010a0b3c045941b01d6133c17a8ca7110b267c442870f020d2216bb4870f110912d6b6e92c481d70b3c072808b099e154c07584b4931f5d2c86c44b5967a0ec461142f58afe596c0b340eb81160b3c07284cf1d2a506c04280ea85e3351c1d88ba4823309741288fbc81d715fc9f982a7291626941ec919f1d360bc4075825721e103960458119010a039438d87cd05ea38ec71442f58e361f346cf8e2881cb022c08c87cd05064f1cb15871f2f021e5c379935702324f1c04587cd2c561e5ca9b828321fe28443838085050a03943e6962b2a6e4f1c3cb90ff2a165e5c102854505ea0e5ebaf8bd885eb56aca1a40e58ada0bd4548904301ca228c46f850682330b3c04282851d2a0464a67831105c612d42618397226a41cc526913a90db562c4c744b593c60e5ebb4886d239e5644860411982320a1404582cf010a0a0c74a89db072e0c74102944926ad0e5ebaf9331072e12d24edd41b2cb62682436d76904ba3f7208cc08b059e021443682a70232329c4ba976924761c3c91a4119a83604644d2d48b048925d689e870f228521b60458085048f091c1bc44b5a1ea44d47cc94cd1ca203921cbcdf50b7212d2123c20527910466baf811918421ac4611402992ea21b41c280288233276c7fa408b848e25141238375059e3a54a0d8283010a091c722842f09420aa475d8119004651ec04583d9236a5b849b593c7072e25d45fc89a5152151ee1b782469d77506c75d4e45848e251472253f5ac2e090c2ec806b090939167228247059e021425082a906ea1284a0d802306963aec04593e396ee326cbaf4ebb86de0912722c24706ea091c16780851c8a3aeca0d8e95055e008c14193e32a6a4daa9f1c1190046022c9f14975870a25d443653e3a78e0dbc1ec83972763256c9d84ebb848e251475d53b1aebe589a75dce4505064402722c247010a25fe226836f17d515ce20f8484848f091c167808505060a14a0d8e95094204644bf804d004615cc95197e1256925fe167824712fe1282164c2c91c89091e167824728360464245808500e301c4226497f9d2a506c08c808500460a0c14284cf2fc2013401192a2883f03b44bf4247810a113412383c707be107c30b8ebb1e9e127c240841b27613aee20f879d048e0f841e382cf099e0dc4779441f848e0f841e38085089a0b3c74a849f083e106c75d53b1a0ca3eaa75dc36b2c0d091e042844d059e0a0c3eb82b7079a3aec880941b2762091cb2d8de1296e0c949a99243a486156275dc2b7079a0b3c3eb84cf0b8e3aec3cd94b69d770adc1e68085089a008c141910127623aec6f0861486e70dcc15b514d99122e2c1d28cd0859f0b3c482c0230f861b2c48293f496f70e7c5bd44b5a0be5d2c41c91872dda3f72167c967059e008c31e95c3010a12d488fc6d927c512d625a84a0859f259c267911f059e126424f82a9055e45341bc511f859e021488f93e3855e042e08c810b06f24d8453f511f899e1dcc3b6863d0c8a021401182830942447c22684b5078e11fc746801ca20b13e460c42cfad32133c3b9876d0c7a19140428283059e12840118371223d0b3e3b980230506046416791052a6a51247c59356a5c34b8498c538799e20eac5cc5331a0565d2c82b43f58f260fd2951c85902cd23b647683789e7b108c79e52378aca00727e8d0ab2c423f446fa8822a36b025c21e822e934b10f44d2519faebe3a6c08351758bde2f5a7e7ce712cfd061e0c382d8934b0bd44d282f11f9d3e5687882571f2945361e580850046191431e876d0ee61bf419297730899445e182830721b13f3e7e79175049e445a7d8c2511f61447e2268ebb220138ee04b974b1c7544161e5864527c502ce05986508a67506cab78532a2030adcae4849ea04f121424e4ebb97d6091c75d4669967a2ff43348c1e85eb44d48e782f524750e460f483912ac53fd68a1974b2475396e3ce8e5a9d370bb4183825d1fa9351616c8a1105b6397c24196ca9a3f123c68dd5c9056d33f68888ceba27e5d2c91b4cdf99be33f25b5d693056d29d668d83ad073e33aa525d7a5259a0de23a2c0230e8a0e543bd959c822b571c08a4a2785a229d24f5c741142126968a68ff5049e467a25ac4b508991e669d88242896b107424f43d985ba053c0b34115848a3b0c8808564820f))) (q (ReplayFast.packedGroup 6 0x541c07c479f872a25945434679848a17649a793328ce74e54600464995c613e456f463b864a178447442a399124e54651416585463802059cf7f04ba41ca00ec01d050a0a0c011863b078e0ac41f080850b9205943398405098a19241b286c70db25ffca0d956f0c2a1c1422280b28c9318ec00e82b1010a05942638e75050a06d4262840507c219cc1ef82a7078e008c3cf863d1c761b0cae18ab900461e7c3b4863d010a172414282830e86127c41394bf21fe27dc88392a31332113c9d986792ebe267c674864910da24d45de486d9ac613e42f78bb68cf3307469c89f323d62d245e680d918362fa460c8e03184119ce1e396a682cb18ec158894502c918ee33d863b003a0a141418023010a0adc20284c50ce61b64365923106f119ce1e685c71d2a506cb8a956f0f3e4dac42c831106ce056c4369389134252da31dc01d06ff19ec550401d803a0a14141831b06261b4c36c867b02d602342e380232ffe506cb8a956f1a8a21640b481d304060adc3eb89d313ae0a920adc2a5169a29ca00ecbd3003a0ac44a2970728c500765e985c70046007433c82ab0c8618ec3398491170e5afc94f94cf1de6056c1bf822f097a01b47508bda803b2f4c14180231f6e518c3b4876f0eea3cf400e856522013cf63b782b7079a3cf27dbcbd30d962f4c2e382850506008cab78d4517a63a540b5844923b93cf634b82a122012f4e33d8bd2860344bc18082fd05f2458a5e9c72502c90e8e5e98be107462f52059c0b309dd3c6e3fd800d01013ab62dc970b0bf538ee36187690ede48da259c5110965372eac48e3a8d8b08543624d81815a4f7a6bfc44927fd34760358ff495731bfc55c46638cc63cf263cc6252d0129763e68a5c978f0f1c7db49ad84ae26b254ac8e915292d4629d8b5093af08646e546d793ae1b5a5e1cc9728912eee011917a8e43008c3904b2b81122caa541ca83177e2f1c29b8bba816707640f080b2944f279c0d181a1202d0b4e1698a26950735fc29e85391b0127de16e956905b5279e85891fd033e411a3d3c2dd05b604b49bc45478f8e151c4fb41e79506598c1e8416583ce059455089e703ce1e9c0b280850b925c540e2828501d63162180d13f06024962181cbc321e231e4181907298f30bf417d90829787347497b9133061241c23d3c33f03cd05960f38023050a07e40b2939f29ca1aee0468617811200ba288c7930f4d0cfe14281c883cf0cfc28886bb03ce10141ef8f1a83cf14442e486bb0c8e185cb8a81c51d2a506c0f3833f054e2f0c7568bd905d631e422592e29d5b112c62c93cd1f211aee19f86bb2e0d14462888085050a0a0c19f8bc30046080c0b58169011a469c42c4511810a5c1c19f41e797860c6c35d8e95067e0d94a0d83e1010a1724323971503ce0c621fad61708990cfe5e183f52332127c17585110fae506c18d802305060adcae483cd0cce0cfc7568a9e867f0f3417587d728360cfc6e583250b92490c26751998a222f0c1fa831b194e0fd44ad8df28a230adc5e183f50c8a18f414183cd02d6127c33395c908961444acf518d83ea5aa2897d28123f943c617f82f90602433a821c7932de531e616e8c7905b5402e915870f24452f0e4b38e952836081480583c710a239d4a4580850b92112ca248bc2a0172a844b382051d2a402c0b5808d004605a40f081e302a61a54b0582eb12ca00a46f98ca6a0172a8418d4f8b889605aa6a2d39702d6023442c4afb9cbe0b6235dcaa106d62bea253c6bb094e5adc83e4afb95422bec153828304061f241e38085220e26243a18d4526c24de257dc37115412ae621084ec90e35cbc4388afb07422ae2550c0851f161724ab683f515420714b8a941b040a51249b09535282e580424e44b5896a329a7c5c085080a2a841fa82051e370714141828500461d0c9514e83a33244da5e1c70515212a864b383f587ea12824f1c1d3225d0fd604283f5038a11143b6c49f0f020ada0f3c1c50506185c2228c5903b607840f3839b0c2a55c478d43f587ea0ada35dd0c9154244f21fac3cd0c7a0a0c01180850b920d2c24f84452202199c5e1876d07ea1aec73d94bb1312329c4f18963994613e464f46bba2021d0c7cb831926c24de435d476d8b92258c19d876d06f13a06b2280d2991b019c4c64c5998b212825a4cb45169213e45a0477397d61e049fa476d845237ac3b6877312c615947c58e810e0931fe63f8e8319193fde2228dbe8ae7008c2228573093d3fd615182429fa349c48054c59888a31627ded18909a64632167c2cf06f1362e1e595428b4f362c2d392349e1b561c2cf95f89d77308c60d8c1917d22fcc7868bd89517008c0548e0115153a6e860830b247539461e482d88d3f176c34f4e4581b226c271dc0232b66252a714cff708663fba629c3a118a526de4db82da9b0f0b64351839a99df59bc6b3407580ea00ba5c2ccef178e0e9c5c24d7f9afe361a6facce102f235aa6cfce5b1d0119c63db86709a732b2c5668acf15522afc39c87b90a311dd63ba939299bf0e5417a4ccf8f9a3c4263dd13d2ed248d2548c57d0c2a191a133c37d04cd055e2cf8f7702ad293601c80431ee9278e6528add19120c9c65149db81922696068802e910b032406888228d8b1da43b786c5246d208e0fc89988f3f3a54a0d879e8dfb31ec64383a116bd19a61cf8b36859f) (q (ReplayFast.packedGroup 6 0x119e29284668c773f1c5cc90e51a4d153e2218f9a893300a4baf448b9842042c63942c999d25902100c6e3054a5724b5e40e78b824bca041c34b01060804159804d02ce5124a9a936102a6021415482af1d86122c1ba8023050e12644cc82770592124c0738bc52ebd0b261008083009a008c4cc80930566021414382772892122c24c837502ce054ca9a936105523b0c15780f727c216b45fc82f519b2267c16484fd25ba123cb5c448b8402059c0a9953526c20aa476182af0566020c042814f289201341a5837900460a1c4cc826104ee153c01485ad0916124cbaf90388b5b5d7cb708c0a8a9f1b2c7d58c0689331b6418c8b4d099d0b26b1082c91bf10f6627e899e8107045c04143978e2e4bd2041c16b022e020c0679475010507962dc85b50b664592063cbdb292d03164b58a85190d021e2f985ef1a81020e08b941704024d8453f8167029e008c0a880c7055e021c154824301060acca0b936114fe0de49e3962b00465124a9a834b018a172414193ed0736506c0e28029152a5d7c75d40c5a82e4d8453f8379278e008c0b39535050e301c0f28277018a101434a41e595f600a44c48396818b505c9b08a7f06f24f1cb15802302ce0544a24834b04ee0e6477f869507b206dc3e187cd0b3e10ac062975f03ca267a062cb77018a129ca4b408786ea045c1a5808681cf2fe495780e71572042e8828c1c81cf19cc60e40878402059c0a7802302a2031ca0b82af05524d8453f953501060acc18c80e70806101424584931332021c1418859093224440e2969b05c1021e18c8023018e49fc1718243056603dc14382610c6e09dc170867f010e1f5c3a7903909c23eec085810720c616ec35c893f2c0512660118def26f2526ca0d85ae83f7361c1ec41e5818a326a092d14f088610dc7ce410b84ba09440f28fb4819736f4afe40c5886e110c7fc81251edd02c60f48e5f1b01020e041811702d5020e26380830162031404185cb2ad902c608b81fb098e5e5c1b786bf0da61c6c38e83770162020c26285cb04020acca9a936102ce0f640a892a50036126441380cb13da256c08540cb8a5a06f40654533888645a20fdc08301cd042e888913f23aa564486540e785664eba065ca670c750316a8c931e81631b2c10086d9055e0de40a9854e811f02c427e84f9011d02c605894b10a722ee2058cd3f09ee35e2047cb9d0a7234d2041c4c70402023c9b08167029e054404194030046032a041c4c70a66023c9b084c5010614bc29687470566071424593252a89020e29984c7092627b4041808f01ce3072041c08f26c2131c0fd8533011e4d8420284c7098a080415980830a5a071401180b11331020e2998083021615b404784050696131c35489ed018a271c1bb80e717b2306c5fe8fff1845039ea0b820126c229fc0b3815114ce33a2062c56d13da023ca0b820126c229fc0b3814f09b25124a9a834b018a0dc401189990ada27b44b28cd9222219ca062c08f253e039c6748c208107042c2b6808f282e08049b08a7f02ce053c26c8405085e131c26285cb0a66031417186d32aca2ae407b8083200d0316047941704024d8453f8167029e136440a83770dba329c2d684b723d626640628a82902b023ca0b820126c229fc0b3814f09b210bc40a81fb26c227b425b950f0a5e00a43a380231fca16bc2e78f4914a244f240ac08f282e08049b08a7f02ce053c26c842f01ee401c8f58083a2ba09740414533811e1b2c88f410b8ada08040479449080a10bc26384c50b960acc3838815021633bc27c85ef1831042e383856d282e08049b08a7f02ce053c26c953501ee042c1b886dd253e16b425b80e71332267c06289ed23d6020a085c56d26c20d2c159810b2aca4eaa085c56d282e08049b08a7f02ce053c26c81510566042c17195650046266456c89ed0a664464058c0a701620a1a56cc0f70bde020a085c70702152056383808f223d020e874900722ba479c40a8082818b0314a0147518cda1d423d6c1e10266107a28fc53b0a7a30ca0afc675153d055e8e583372ff504be00e851f0f8a0cac24b82b1099a12243d682ab0cea362c7468bbb06f2057c25f8027004204bc07a8a7f02c611340ab85db0859147e15887ad0a3e1eb41588d8b0cfa19d474682ab099a122456c97d5195a07e4013802101ea04aa56cc4cf0a9a362c74684cd06f22b640fc8449011236fc76f8cac8a3f362c33a867d099e14d4266849106961564a71851f064a2ef4a5181b72ff600a4b4282a2977b0d2c1bc83372ff600a44c482a295b307e4b7d941700e241942cf8cac92c7258c6534acf95e22b3c56c4bb78f6615ea0abc44d1eee395c0ab96b2959f08ac5674a8b8ef25964b3047ad899a133c00e8023092219f433a85cd06ce1eb405a82810586324c18c93572e6a24f49cd8bb703023a8a3d6c367055600743d681f9291e539418c8d81050d1eb6155801d0b9a19d433e84890922133c2668bb706ce0dd4266801d06320a1cb9a95731f561eb42268163011202345454bb7a73612c4b178558827b36fc09e46538dca194a4e6c9cd08d52a7e7288a9e970f2b6ca198ae292bf257c7d04b4d899a152c0dd9735097d1eb63d695ae9693174475646498c92329a589c55d0ac2158c6b94ab9a99235c2543c089133127ce58a84f9162524d629e8c2290db14f458d40f983e6) (ReplayFast.packedGroup 6 0x29c069880d23b24aac8f7955523b2029c76d89890632094c9ce82b10745094e0a491e11f8220e4958821522f21274237847923da478c21896468293448405d91f10b7e3f0441e930104a6478c0de91e50c0e052433586308293094c8f181bd23ca3f0441c8149208a044c14091a9088a4acc24e846f2b41094e89082531e923f52129c21522f23f0441c929b2cd60fa40a490450ba6044c89080bb23e216fc41e930125664ac41068ec11d7a112c129828b23ca181c95d9315106a1d4c3d8866b0cda1bac486849d0d2611bcb1f428baaea1654089802300963afc0fe8fb7250607e42b44149a24202ec8f885bf1f8220f49808841100a20e495992b1007a05247ea844b25be47940de91e3215e094c0cf89891601094e10a917923de13048f691e9086e27720a4ceff224200f405d91f10b7e3f0441e93011082201441c92b3253608548bc92df23ca06f48f1814905123c9c75e91211f8220e49598eff007a2104402883d260202ec8f885bf25be47940de91e3215e4a6c10a917902920fa402a92ad2ab65574b3d82b505160a347e9817503da047469940bb9f82210440288392242094c3a182831faa46a401b8ff501ee044c8228099017642bc0ce91d89feb1d0c7ea867b050646a49598eff093a11bc7e991e3037a56848f24fd3842a45e49589647087247b277fd121088a3d248f14253a3c219ec12980852399094e10a917922423bfc7ea80451f8221043fd91ed087e094a7e0d1210b7259dc8574fb7821e029c4a5931b1b9612e434a95ac80ff015c21a807e97af41148908af323c90c560338df0842b3f4c89082151faa09747db829923520a24154884d10724ab443191e51f823fd48f8801d062a0bac5eb4ff5842a3f547db829923520a24890884d10724ab443191e51f8209742dc860904d6002cadb4fd3a24208547ea825d0b723edc14c91a905120aac15482a7109a2a8441c91f1255a1824431826b23ca002cadb8fc1888210ec8f081bd23c5085610a8eff23e138fe3928c98842b3edc1538067053246a414f8289042a448475f8fd3239a096c7fa92eb1f8241148ec831505d61e7c93080c903f2219c71f4fc1a24200f47e04ff5a242011c82290af05fe4d127e9cfb70552019c14c91a9053e0a2410a91211d7e05840b191ed03d23f4c9758c8d008e4784822843d29ee4b9ca624fd3a24242bc02091a91d7e02344338fc12c6641127e0c42f224216e4a628855114a0ffc22591e094b716e412e884d0876296a7dbd1210b7242bc0208fb71312089a7dbd61723c644847a48fd5010642bc42088a52c2e478c0338ae923c23e86225898c9edf16e452d96769e9316e479ec25d2b753c9e9df91a890d3577c00588689dff44848578285208a47644c4819d1dfe1d0c8f04eff93de4f02779d6b10fee20ec2c495d29007026494c88032602556c06083a9070d2f5677983b1075e2f52779cb33075a2ce276fc37909ea4c6478f4b4f969e287a75dc47908993a9639e942e9d47033caca4e7f90ba5432595cb2b1cfe3a86041801c9657008c43a85cb039203442638409271a07e459593529d370a04a3b4a098502282274ac7932ca539fe6c481c89caf445c5e24e518c8621d20eec1dd058602d4a47420184021e026aac5610abe355271dc047021e1e92701c01d0939124e249801c9bf300f4ac295469bd3464c81e4dbd8e2e3f4a1c8c39117c9362e2cb85931e4d361e0db950f298d28ee1f68a3a8d6f1124250412f856604ba1a4c6b7069136061ba86d315c130f622486e2987316043e8849c986f30dc3de8c3c986f30dc3db8c389af31d0c0424c3b8c1209b2386c03f0e1a5152618d01b21bd30b636c832a96831e546f4451f96822d1461d8c2d0962147a5a0cb410a7a14e461884b118692d065a08b4b096228326b9d29301f917fe2a284b10bfe16043cd969c9a3f044c25042f785ee57ea048c0190042024207ac06301e9186e21184f286ff00741bf867b09410dfe1bf8d350b8e131c26286d90cf639d400e849d0c8e55bc30d8d1f056e562c37187809a8b076c3d6437f86e20dfa69fd361040a003c69f4d41884612ca69fc48d040a51242134d398676091269ac67b010933be0b281e8992710dc22190008c5f443c3174c73896227b2600c8c909552f6e5ed94e920d12f6e864905d033e494a4f5c7c316ee27ac603432386464a925e9cbd322ae0c2483c4bd3860e0c148714bc59d3644d25decd8901092ee62e4808497470ccc5f24651899e1334832854d1b4e194425f4349aac60d225c4d25308863f9a3a6c7230e9a0c9234ec4e70bb61a743824a8b96ee2a2a5bdd43919112dde3ca879d0ef12d360a7816895b30d049ed9426927f16fca0396b08e333fec12e82572cce041a37ec5d7085510b678f95030859188e37e8529927e0eac5bd447b8bde4e821f1c47b015e14a41f143938e322f32056c0ad07c6188c1c94a95a70e3252542c77d0c461d0492849c193822cec5d285ef17452a0eaa892c694cf3e3412e90808e33305c5f48719183129460f292f48a5314a42354859809a21624e3d35b24d925961508ea48107045c04180cf28ea020a49fd7031711209e1c68afa902b0c14aa547478b7618d498192d48107044c04146bfaab244d2339cca91cfe328a292cfc126ba3fba041c117010605aa043cc11010e350a041c1170105)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43ac5528d2509a6439c26097971cea34ac5858d2d19e21c5c5a74aa5ab521304a8a4867821e008c0248069064612040aa82052552219cb194a1384ce360248cc2671f1e420c01e85b90e86112c87689192d6220e4420883d256620149808c5121ba43ac21b8c0a927f045c24e491984ce3e3c2258117123111b604d96b108da2a9248cc2671f1e420c1288c8d212d11b63038df90a7624fa145c5b9117a4acc42189212cba17c498a426788da408c48c90ed0516420c85f8cb10b720a0c42690cf214220e404c92ad04ce3cf486e4267ac2e4ce4144826700fd2466236891920450e5e12f83969233420c2d98033109a20e4420883d25662014980891918a2437248cc5b31e7911b684185b908da102421784451a724372236c28521da420c4268839255a0a048508609219e0974658804b0b2624642368f9706320914af682892c5111b62cb846d1b163a7403f880d1312545a48cc31b06062f62236c093004e30ec1bd837d05be01fa1f2c3e51f1e19ac8418cb114b6595486e43e594260f9403490dd08da325c84183e500ce425c03490dd009e19ac8768cdd04a216e43ec8915123e246495888432602245caa393150c6211bc81190e30c024c92509c3e500d24374225846c87cb0f9486e846d08960f9486e8a1308d93a96023975a87cb112415983e5131a43621f2cea507ca420a752d08304a2595484b4db18b0a4c6a671c04715d511b684190d90b7219ac219846d19c65c22236d08308160acc12d8251217e425c033865d1bc211b4048816109e6389c6d8446da106436421994f711424c04128909700ce096c85f866b008a16e41598023003a0aac8769297262a090c871815302c60234244846c9b6319f4a564cef814e008c0238dcb0d2a369a236ce270c0218242368cef214136062258f8e9a730974adc4d3380ce4baa672c04925d5338e48e88a529ed337621b90ea999b0a6414494c5214132c684b8149088643aa63ec2572c95314622281bd25be438a5efc4792ba1061e0db89b72852061a5ebc0572b2e553a037c2291bd65624035806f1b4d275e97789d72c3d2dee42884a0963f18243af93068cc319847524b0186be0d4c6664af59e06509a570c42f2e9528ae04182b693bb045c00e49d9acf248048fe875923fd0b0639a82c1294926b601f964c934b16f49554885804622120eec0832fed060604181f90f5a008c9cf81b12a16185c26380d10d2a07746d3849f01060ddc0c0461783f2008ca4794e50d764d820d8c1f9004606c40da9361014605f402386168f5b008c0fc816902d602349cf8694892b2dec65142d7ab920a04947418181e60ada061c1f9018605a40fc8023277a4e7c06886948187030c04181f9135a05844ea818100464ef49cf896901a206c41cc80f5278e130c3d640c383f226b40c083c90ad2008c06182d7277a4e7c4d240c383f206040d680c3278e1252061c1f9030226b4041944f06ea0b740488377035a06c4013816113aa0f242b489dd13ee3b6c51589d90556020c0614a2b89122daa4eec3c9071e09c470d848301e926b60fc8023110a4ef2391d0d321b511c623890f487231c8c1c8490d85da5da2440c03d2b7d217618d87eb8606329a3c7c5b92a8d1d4e07083028e432a249bc46cd8492167cacc46938f361e4c2b28d388aab2aec5ee8bdf1cfa2f221c0c793066e2a7a163c2c72a7e259c0eb855507420e022aac555058e54fc3908ce50d261b346c08c068d270b1ca9f85550e4233941ba80230d251c86383937f19a20b1ca9f85550e4233943dd808315ea075c0f782ab1f5a31441af83dd01b2225c4d8880f00fa512c66e81a309221d4a390c3750e411bae0d094328d27191431e878e83af075c0418ab083af1bac67181d70d251e3e42e969e83af2e2c07b82c72a7e155436680230f1e1f0c36686450c7a0dfc0eb46eb97161554163953f0c861bac5d986cd0f1f301c58f8e9515c214d49fb834b0ea725ac7dc46eb971607cc2aa87bb05562d4c7d680d906be26c41ee807d112e223c5cc8903265e12242488ba91f725e2ca7f8ed509f232c4114978517551a4e335937e8aab45342aa8b7d073e2d822aac3a1075631f2287c2ab18ad0e06287838119c9143e5c58cd1074a3224163953f0046143c6d886450c7a2174bac450f971633441d28d8119110e065c58cd11f724dd47d682b315fe1ee40f882ab18ae03641e08cf1091233fc32a8381034615e447d944312010f063dc84fd00fa143a1c0c65501b21ee41e0855d01fe517c4049291070222fc480878f28563ce436f840b29764a82163d5d72dea2e2a15ad36927d250d2146cd2f19e20eb4bb4428b8696269a10ac1a10275052602a89ac81a70bcc16340bb8fd628aa03fc21522f24484128814923c2448405d91f10b7e3f0442088050ff6034c07b811702263f54822807f23c62f5cb3d95812351034e890814923c25d2c06991e3086247b2069cfc110724acc0699045224205248f080451082201441e9301017647c42df974b085e4b7c8f2958108f246a42aa849c81a7034c0238fd5224205248f08045017647c42df8fc11082229444040d38292478489080bb23e216fc7e0883d26022104452883925660a048d480d323ca4c54a7b95a10cd610bc129c46f0939034e05d91f1050246a430491210292478402285bf1f8220f49808841114a) (ReplayFast.packedGroup 6 0x1c3c20784c1218e134c69698051a49103e1f283cd219a432c3ac8e2c857b01cc860814781065f3a039c09720e601cc8618433081e3dfc3388045079a43342de82bd0b3a0ffcba59769113a229c450825b2566201c98090b10f420a64054828104fe54bc80c83332ff631340a3846b2189051e3038a272cbe2bcc04d866f08b2051ca2a47a1a0e601cc8618433057a5d2c12d90b1079a43342de804507fe2274956976905c6167c2c985d1081e3dfc33883e70106426c304930715221d3c33595a70d5a0f9436e88810f420dbc862952f0512218a440c3cd050d1e860338dcb030237c215ec07321861744219840f1efe19c4a0982890532426c1e690cd0c1201142078f7f0ce2019c2de83e707fe5d2cbb4889d04b64ab4ad390b104d257e415e90a48e2316f4aed886280e7103c7bf86710bbe585c224893700e65f9414490c508de3d4484d4671a11241cc500843d2191103e20790728c8719bc06b9422881f01dc0598a2f21910f3683983cd1efe213442088a5081e41cc1e68f7f109a21044028839256602cc14290190506426c314867b0c862204ad080f708de380a321c84d10761f7c41c92b10b7243140de90c32bfa57d452d87a10c9a4fc49958670881f53e486043cda0e616e41429019007a1d0c33d90c1010a42c412d905f1082229486482fb887a53da172c2f905ca0bec83743cb9b7a4f14896424f812e012cb19422f850e044c15b4097812e54ea0eac207107e24e417f87110eb21ad204bc0972a6a01242078097206e07520f1c037049e110ca3041d583aa078c1e58deb04a2025c1e68db501060f947c795eb045e3c8c3358642879b213442087fb1bd609446f5805507ca3f4c11743cb83c616e46f585d304a2020cae695eb045e0b8c335870f2b95078e0f18e6503aa103c04b8deb07960f347c7822f2a6e391c387843718c2304a0f1ce651b3237ac12b8de5045e110c53141d5812e078c0ea804902cd1f861858ec087d70fac04d87e094771a1409184bd89a64002207c097089654d21e4c191148d0b0e2db949e812f0f2404b82c31a6a12f471b8a33045d0b0eaec8097058637ac01f822f080f101c21e949c8793025c6f583c9079a576416180b5007e0a1cad880832bd608bc335843d07fe103c4508e611c9a4c04513486984ae21a2359c609152117a64928939124216d43428a3b0bd21aca800d59b2a993ffe3b587710ac9146e28d90869ff31efc8be4ff5827a4b827ead00d088649e2531c0551fa61c3c5314fd3888625c2531d37d14c526b604c89ac85ef1d6c17b4fb7a5ce3eda5fbcabf05662fda531c25714c53f0623c9324952f16f454b42f786fa0bda74bc49b025e127a328c51d2c110d0e0d580a70a3a55e474b85a50ca10bde1a182f69f73181c04d931128d2205a7dbc37d013e30ea541c12315053e860f795a28e8f3e842c687469f5b2c5c9c28ac49707045c2178aeb0b4d039e07388d4966f2cdc9c08b829f4316ec35c93b926c53e3e034844725d50ce619c8ec29e7b4db442d42978c9e0a5a793c3cb0e06159a78dc59f2cda0922699c0491a6538b66978d2d274a38b23bec5d1086e17ea30ac5af0dda18543be4f03927225b277fc33309b13bf602b843908293b060208af92a963c6c4204ebf8b263a2475ec10f09825f3cad44e7f822656224c1c155106e260a739d3c1060a27ba71fc6750941389e4208041061639ca390c0230e4111b62df846c944f16f498a420181e608024e1c43913851f1e3e38a2687031e8c1c04d8b822e3e8249bc449126d1bfe0a795ac8c371bfc30d4c3187ee30c2076c0ed2ee92ee60c2928a82cb01ac0b246418c822ee20fbc1f7010646326c0d3d12a0135e60118efc85a708641694a918b7a4a5a13cc02304f1294e1e490fe9307020c4c1408ba56e022a513c73f2d0d191610285450b01190e21b8f6e89e32f546048be107562d2a1e3ca2713ce41440ce90ba86ff3a84321837f14a6191431e8e7f275d0dfe3218645010a4a9464b83c706fe005400c8c9518164ebcbaf86cb1e1a26221e3c2af16562a541bfc2af0c861b6418d808315410abe15882af16f60abc1e38085177212841bf8c951cea4a9400c84c70aa22624b8a8381152110a627884ef0bb610a26b7d5d51b7d34e6367872499bb33743dc87bb19ed33766a187c119f5333666687bf0f6a35ba666cd070f62342a658d5392c6931461589482954b00ec4c7c3ff114e20744c7870c945b00ec40b819d131f004409c43e5945a420c13390d92e965da412e825b04a23e3c85f909707ca54bc199898887cb099c86c8a2d154a0f9487685bd131e408c1ff889d255a3332516d0eb04ce10f486c498fa10643ac13390d9087a263c85f825b2e95263e13390d921d610f484183e521da28b47c78047131e094484b806705024bac85086092106094484b83e521da099c86c90eb087a2a942de844921ba0ffcbb4929711460b8c4c485ef11be4dcc53290e6931f420c133898e945b420c8758267145a4362552c26721b20114841493788f25842434c4410b6e21a21f2c083126e3e3c84183e504b2099cb2590d887cb099c1f28085217d284e2209700926f0f946bc801d06060c6c1f28e3e923312dc49b426787ca389c1338f8f1232408c509810f0942127443390dd19ba389c1338f8f1232408c50983e5021e128424e886721ba)) (q (ReplayFast.packedGroup 6 0x3b8a133c4332af909661338f6304b25ea2229c49b156615f46e842599cce096474f826705063d8a12cc5d51e6e114c6db901904ce3d8c12c85c91d6242ac7768f2484b3026410685d51e6e114c6db82671ec6149c787878f1e4a10d445888430cf64b5c04282591db11e3e2298db720323b4c63e8e8a8a4f175479b84531b6e00cc80c82671ec6158c2b0855d2f3a06f400b801b07ca3c941e8960d07d2015c3c78bdf1e8e149c48c8f570b9e3bf421c8eb497bf5eb409196428f1f06f479283e508a636dc2ae84c11e8e270c7ab45d58baa3c3c1338f6307ca114c6db80332f6222f445c8283100e4a9c74f97ad2aba3d1c0cf97ba8bab114c6db97b125662274a7c445384ce3d8c3c78f371cce1d0c78790111bc6114c2ea478f9cce408c1338f630e863c3c80c8ed317be3a2c6f182511dc21e3a811ce671e4a099c7b187431e1e10ccabe92b1113a53da80cc2671ec640644ee8db6a033399c217825d20323c94222974b1e1d4066733842f1dd94046133979e9ebb4b646bb4eedaf3255f22eac5c52fb5099e1338e66874f16f41ff426784ce3c3c1d385d5087e3d5a2eac2671e1e57042ea44358ac6158402b8435082517561338f0f0baa3bb21d3cdb7022e36dc1d38f0f1dda1754770c841114a53dc229c43d1ead0e9e1d38de3007a16fc22584531e6e06f47928ee1191a3a2a770c5d10ac61584128805f20be3b8420c445388960e9c6f185632bfe22f44218c8d2d62094474543a7874e3c3c133c2671dda01042df855f0aba0c1411388391082232447a97ad1e8e13047ae875f0342150a1d3c4531e6e029c6bf8f2505023bb474f90110c1201142df85630ac20ffcbb49307113a0e9c95692b11876002c209501188623d5a2ead3c107c9114e023810f0ac6157c2b0860708a622d495988ab113a53dc217975b1be23c940278067083217547454db183fa55d42ca8db09cc306ac0d485691cc129ee102815514f53cf679e8958a01b0d2c800c5ab057b034415e4ff1811a2cba76fc28127b206b2512ca250892378437b8ede950f005400f8a869fdb287cb668e789fa707e4011939f13313f3e020960e9b8707cc6e145498a92154c0d84ee990a20ada077c02301de09cc7744f5186ea1eb271dd48f02fe185a2a4c5530a911e5602381a90f49160621b90d08a9315240fc8f510b02076c71d81ae8b033d440fc808318723f3c5c781830b0211e4a8a8df48b033d440b081f9010630e42c08795090a3dfc02381b49f9f3d440fc80830092154c95e854918721e540b08f7f1f9e03c42fe84849f9f33947a84f7f804612040348aa49ea3154c791c885263d3c5e7618ff09dd31a540f44ec3887a10dc7f6494ba6c207e444281ac8a93020c01181f90aa64af4bb789a90f221e540b58169008e05440a7905b1296152452b844b18720c8c7954071890e11240384eb78c160ada36bd66d2ce21b5c75b4dc794e2371a755d46b0bc218521c4c17507113a3678b80372b69346e33d849d05062dec68d44519d1a1142751c25b1d452dee1588b7a9d1b096c7464ea384aa440a746c2552049260e80982512021025e04b89828673025c19c4615812e18521a1c09706852e3e04b8b8e9ccb025cacc46cd812e1b32433c09710cd33be04b8cee972f025c5cb4e61812e3a8a71dc0971c750d2604b8348856b025c15a4d3f812e34fa4f5c09713d51bf604b86fc8723025c1c84827812e209a3a6c0970e99259604b896495f7025c57d40b1812e02c20f3c09703cd19e604b86789b3f025c6cf4e5f812e3f3a6d3c0971b4d393604b95ae9c97025ca8d4e47812e558a71bc09728f938b604b8e5e8c3f025c30f461d812e187270dc097286937d604b924a8c73025c31c4deb812e3a326f2c0971dd1374604b8e4a9b8f025c7554dbd812e386a6dac0971d8529c604b8a70817f025c05f400f812e003a2ebc0970bad02a604b80a89423025c508493d812e24f2460c097118120de04b88368d2f025c34b47a5812e1e926ccc0971b8d348604b92a88257025c0954569812e15a22b3c0970acd1bbe04b86ee864b025c19241e9812e07a265cc01d050d3216a6884b11971320e0348df098c328c460b47a78f4e4ea2629c43d27f1313604b81f9106e066a609c097172e5c6a5c6cd69198237d46514b7983da07bc5aac08315fd2bce6708baf287a35aa552c09703f22de2523cc2317d22fcc0bc8bd89403054c97e484b840a212a443d2d31a09220631b887e8f431f44322467188f210922fec0970092112caba8ef50f4a16542e5846b1ce2348222ccc831885103e06d80d916aa314c5c642bd80464bc20cdc1f90335094e0cf8aa483c70c140208886816741cc03990c101060f3486682bd1efe02cc0f190cb08b24064b58846d107217f486292b1037a103c861866b04a657f222cc1e3219641cc15e8f7f006e02cc1e690cd0b7e01cc860965d107220f42fe92b126021024a8c859507ca1d6495d90c5037a4c9464290c283c741cc15e8f7f006e02cc03990c10106116433584c721920f94221870f03c606e4b2e9089218617f437184a12fa6304a2fec8410ff641cc15e8f7f006e02cc03990c1088a57148614459857a02cc7bf907300e6430426390c907ca110c3878dd10bf9103e15e8f7f20e601cc86081bd14b6430a15ec0732182112caba85cb07ca0af486190c9086e) (q (ReplayFast.packedGroup 6 0xbf412c85471dba38140d68f0b0612064421a8e9305ee3aa406880c9019e008c0d481ab068604c477b802f1aee01bc00788b51cee3bc445588dc886b0c243ad85630abe390c020930d1a6e20e4420883f1df64acc40d89390ca204fc4b68ef70022581217ec54704b2163c17e8dad0072386423984412f96298479d889d0a3a4ac499b843508f23c6217ec2590b1e14fc6ca804305f914fe29f82588b1f151c2c7842f0e8e10f4239c1ad1ea63864796804308e51d1e0878dcb19de152423e849a8b1f06b43a38f530a8e043c011804704b2386402197cb08e63cec2c78f2c8e8f1d1c0d68e230f8e3834bda88b32b1d1f1e2a3810f0046011c6e5834309991d1e12c85610aba588c530458f8686372a2a3c1b904b237346dd804305fa376229fc5610aba52bc21f962288e75ed44598400874f04346e541b984b20e9c2a3803f2f8606e42398f3a8373151c12c83a70b760f440dc858f0a7e38342af851d11aa349c23c8e090862386229fc03f0b764c2c45188f30a7e38722c7c259074e151c01f85bb2616228c479853f0e8e09641d381b90a8e163c3ad85bb07a2288c771458f807e16ec98588a311e614fc2af855d0b1e1d1c28e8d650aa2357a3a3c4731e99163e2dd83d10e8e0c2477145478f8e2a9c1d382590982151c6f38e1d0a7e23dc42197d70165151e12c83a711e22a9c3e384c10a8e163c7a681bd0ffe3c722c7c3a7035a09642b087590a7e23dc4798843124a251c2c78aed1c61151e7278f2f1c1a14fc2a3894696431c3c22184fe8f8f23c412c87c71e525f2446988431c1a251c72747c7954e15842ae81bd16421f1c5b2d5a91aad1f1e0de87c716c753843c985fe8f8f06b43e381b9074e09642b185611a9215842468d250ac235746ac87590a8a17c479f8e5d2f8a5ac2590cd55037a56a2589c4792b512bb64e796090f8e12c46ae4aa791e23bdc1d381b904b22a9c7214ae78ac215742814aa795ce3becbe48aa711a52b9e5118f050a7e23dc553c8432fae3b72511c55f0aba147446a8d5f1a4e12346b085f1183523c612c83a711e238147dc8edc939f157c2b0855d2fd6355a478c5632bfe22e495397c92566248446f88bd1086181c2dd85610aba23c44e78947279e5ac46ff86311c321ac42f884fe91e3158caff88b911e614fc70e8fb91dd523762b1856115cd175604d85630abe17521d3c1ad074e3d4a2ead7ab0ba90e9e0d68259074e3c843ffc5610aba10dc3ff44558ac615842ae843900ae3ad420943a7835a0e9c78581bd1e66026c0d683a71e1609642b1855f08aa22e495388f32f923d0c71185d509823d6a1d3c1ad11b906e60d683a703723c2c46ec03f1ea60bf412c41b9835a0964222844b1e423d4c6d9870f0372398a1d3c42f04b215842ae83a7088a112c5768aa70e1e13fc46c88dd256223c4abe853f14452a9e55388ad0ac21574387957d09fe5ef478a4aa78ac215745534aed9e3236b4abe88b11086213472c4a2389823c722e0c8ad11be288a1d3c42f04b22bb401f85c1074e0bf4be8889c95db096421785610aba2bb46d084491de21ffc7804aed84b22bb44268e4295db10bcb0c4a238ac2157428049cf8982394a4d9c301074d23562b1855f0ac25f7c6a445c1936610bc12c85c12fb600fc0d685630abe235417e88a31ea63cb4479853f08f23d3428e8d4a936710bc12c803f2f960bf479d49ad885e55f24a0c4b116251ffe3878aed2af91e3e7498d771ded11ce2b0855d0e1e10f427f94db08e50bf62b0855d05f917562af855d2f5d17262af855d1b525f8c6d745278b6a394c79d825d0616110c76043d193665ec21e6c51129c10c06972957c85fb10f4a7988d4835b020c00e828504b20a0c18083cd035a37146e697dd1b9219ec1838c41093a376441c92b32ed235dc2188dd308f2373a0d6c259050a020c00e8301079a0bf40d68edd0cf602144d641ad84b2020c1428301003a0f3417e803d0b860a0cbeb8841114a0f4433d849d0942021418d81ad2a221e3a0d6c57d0afe0c1c30c8e7108f206b42938e05139e3822293c55f0ac206745b185ff16c90f4612c8301050a00741e682fd2fae21044528f010b86544217ece3d0cf6021472c8e3905fa1c4c6f385610aba0674281940502750f362af85c9254a130401883d1079a38f46f38e5306122a0a1e6c527079a25347724527860e5f5c41c88411192206cbe48e13033a04ea1e8d7dd1b9236ec6ea8e2712810c06141801d050a096418083d10b924a9401885271b8a5f746e485d51ba5149e2938e311c7a39747278d770ffe3c1a293c2590a4e2f7a47ac8410ebb23d42a1452784b2149c7718e0d12822f4c0d18b208a4f158c2af809b08aa22f440388431e0e251c1e643d185060f447218dcd007a1e3a1e8c2830cf602141e8875d1446068cbec97dc87a3376c2938e5c86030074142825907a219ec24e808508f231f472e83011e0a3c74bb484311e9931f633d808505061d7451181a31b9a5f746e783072ed210c46ec4a239dba38f44d6ca231d911d763ae8edd1b923a3c2e089ac8ebb157c2ae875d0a8623dc4798843114631046e097e71c85310618397d72af637322a3c84311ed0f462e492a5002e0f4433d84a10a8e0712293c03d0a4e1e3a5efcf2f1d321754775478f9d263bdc76e85d59eba2502293d7e7113a310495983072f62) (ReplayFast.packedGroup 6 0x3c6470481af019a07fc24397bf11aa3c520ffc0cd061206b20d7c43d003506b600d81ad1c3210f40d781ff0abe349a0d7c01b035a38640ff82bb019a158c2b0843d071238241a184791a6106b606681af091a123c0d641af80360fdc46a84c8835b07fc06682bb093a11e4a8a81ff035a03342b08d55292606bc5d541ff857603342b18561090e23542148d48835b0aec066801b019e0f3430c81ff035a06ac78e8479084a17fc48841ad819a033c15d861903fe4f9c0d6855f0ac2067c5d6834317550f360d6801b007e157c2ae8f5b1ea611745c981b88713006c180c5b7035a00fc219830107fd0aee15d8389003606b42af855d1e5e38340cf854111e6228c2ad42bb80360aec0d64389819a15141c480cd0036158c2af8d4b090e10f41844389835a006c79682bb8b6e0f42066c46508e6033c06684c30ac215746ab85631a9a106c27a865f14da033c2a59683300a0f344d186db2c365fec5c640cd8ac615746a685611aae29b427684730a6a116c06786a90f161e1c69485270a0611fc21184c328524b346708cc10a9635ac1d4876312aa21f4579838904c20aec65186db0d8e1b4c2d788e91ad2189c2f680cd1acd140e23980cf0986140a293c55d0ac63534239851d08f2140a288c0830941140e2ae856116c913be0418ab489db157422d8bae88e7273c00d83f7099106be0d6819f035e3c7222ec1ad1c46067c7ad445b8a0606d2214c5630abe10a423c8d4b068717fc3c98342885313b482184ee83ff171c3b786770c8d06be0d6801b007e10cc4d9401b835a06bc0ff8429003610bc06785cb098e55b4262845b140e4d9222dc42f088610dc6ca8da50ce21722214c0cf0b9610bc263956d1c3236b47a685d508763cb40de8f18803715842ae8d5703fe033c2e581af085e4a9400d8015098e131422d879b0a221194297852b03b2117421444658abe15746af445b83fe033c262936485fb172cab6816a83ff07fc0d781ad05fa3c2c78084431b423c1421784371de2116c77b85d51c09116e30c8479126e19c424d84650bb617fc1a1c79119090bf60ff8f05035a157c2ae82fd11e615040cf8e0485fb06bc21781ad0ac620fc45c95ff1dee390cb5882511cee3c0476984371de107fe0d781ad019e158c2af81ff1e160bf477b809b06863d3c04286011d9a116c45c8f0111be1c5c573434383fe19ec78541ff835e06b40ff834305fb0bf46d0842f08a63bc421b8f0088a711e40348452868719ac2b18ef72bfe181c95989210b6618c20ffc1af03fe0bf46d0842f127d0bf62218f0083ff06bc0d6856303fe03dc17e8ef7022e3684019977c85fb11e47788f010872045c6d041ff835e10bc0d680cf0ac612842a284c31c0a355477d97ad119a22dcaff8b131ded06be0d682fd035e0d0c23981ff0a07157c2ae854d1abd07fe17e81ff035e140c20d8473035a0d0c94489cf09dd140e23985630aba3532239c1ad05fa06bc1a185630abe121ca498d4a868738142b1855f0686121c5d48d4b033e151478243438aba2ebc0ce8edc83ff06bc2b0855d1aae158c2b084871a9106be17e8e05035a06bc0ff8f05033e2e620ffc1ff0613157c2a28d2683ff157469441af8abe15740d785530a9a34f20d7c55f061207fc0d781831a4d0c262af855d2e4634f217ec0cf098e06d406785cb035a55d417e84450612131c26283431b2a36946d597b92af90d0e1a181a51e3210d6bdf8f14834b069422a88ad2f823cea1a1c033019e172c2af85610aba38647048e1d1c2606947848343115a161c33f8df711be23cc1cb84ff0a8637ec383874f06221b721fdc305262d0c2606784c7035a033c262830885fb033c2e584c7254a131400d82fd06130c2470e81a301650d0e2b1855f024e38bc70888cd1c1222dc0de97b11c190c260cf8f4d2f7e3cfa17ec0cf098e172c2b1855f0ac215745cd8ba1173a2e7c5b18423037a2c220d6c1ad1b750bde348812725f106b617b8dd91146237c0d68dcd0ac2157421e850085ef06b46e680430372376212cc8a3037310f41fd41ad819e13142e58dd51bb255d46c784432f7d06ae219830115d1033e0dc81ab035a377c067825905ee37542608dd91bb623bc6e981bd0ffe373a0d5c0cf035a09642af855d05fa13040d58e191ea63d3447787591e5a0d0c6d6810f1b960c2472c4343819e06f478c8e1904b2158cafe8343116106ae06782fd098206b412c87ff086a06ac70e8e231c1223bc0de8e0c835709640d588e31086236495980cf035a5f3423981bd1c9e5ed4731447384b206ac47188432f9a1ffc724443584b2033c17e84c10ffe1c3c23984351c1111ce06782fd098206b412c81bd08e636bc6d488ef1b6511ce067804b1f1d10d60d682590abe15746d28f1d1e42043c3ac88ef1c923c4c1858dcb0d6a06443ae89428613064447a894685fb0bf412c83091c323cecbe488d30687210cbe68e58861309640d588d911925f242938e1285fb132c067825905ee3cec6d587ff089655d475f8f1485ef0964be488cb11b60bdc70c894d1cb10bde2b0855d0e1e140a0d5c5610aba2c820d2c5630ac25e8a067c4cf01060bf472180cf0a8e096417e8f011c0a15842ae89471072210495988e1034a5c6c6d084430a01069605380a50f1d033e17e8259035a3c2c2dd855f1c0a3b743ad8309019e3bec0d292c6819f)))) (q (q (ReplayFast.packedGroup 6 0x1c7c0fe95ee81e312240788585266d03c60358281050a1f2c078871f080657ba078c06b025e06ba035c1af05620a0433a82ab106200343e587070566008c36586971b7a01ac24484912cd203c406480d1048a149c226424581e2131c0d840f180465624ad98c13089a012c26284c7223227b475384f1005233a4ac3879e80d706bc33a82ab001a0acc035898b01e2126c28f850281e300340d795190cea01ac4c5871b05560acc0118f2b0a060054010806f2b120904b578a57030607e46da406baa3206bc365834b056219d41558831001a1f2c234848d00d603c46f88f17110a4f8a078cf2b0e36008c07884850d9e1152035cf2b0e36008c99382450d9e01aa234c2ab0566126c234851f264d11a600695190566143478b849b0f961b2c1588831057b02d42a48c9b2ebe191460741af856606bc248848d0a1a05aa0d7c60b26d219d437a82850e4a00341598023035e11a42268047057a58b44b7446989121c9430586f526d219d414282b30046012c26284c7080625bc275962d2c3a4cd423441af8cea00341598023093605ac7958047035d149e07a808902c22a9228fc06f2a125622289d7d51959143624d8ef50a925c6a281c36f04851406155824289d7182c14095ee80d701ac1208455090910b63dd8dc288431ee4658440f8db23a5a1c0c67d088a0acc28080b50cea0034224848909221084ac495b3056259541c082ab05020d2c9b08367085a24f418c84eb0a6a1b64281975f19b25ae443896a503ee103c95f450397f22fd4a43943916722ffca6b8c0889d70acc280800d08921114244849108425624ad986750cfa0ac4b2a838106ce0a049b0842d127a0c6436c8449088a1244210850105660a041589655001a1224ac495b30cea19f41c09361085a0b8c21784eb058e5d7a275cbf919fa2ae42648c7b0a3e13e460e442d89d60e521c0c34b06f2054c216838111820c943a0874b13da156416444f5a4c6218c8df44eb862204ba210c44902d500363e582b308420034a8c871f190611b427593532b11108e49e8318801b10843e582b309ea108c3cd86f70e3611b427589e3001a133a211c67517760acc2108c830f96008c38f86cf0a0614348e588852b66108c69f849a8847123421189808a071f2c38f86d305622eec21096551906221401485ac88431084280c449110910862488489088a11242178675050a1f2c15995892b660a04158965525962eec276832510de1b4c36785010842260443f93b08a03008c3b288e9005215644f6975f19d513fe33a832489eb182ca48816a89db18747e044a9887a110c7d8448f887a110c7f94473887a153a236c79b0dee1bf20aec15d1f21119603184848707317c1c18b0e88bb16fc57c87592ad5116e85b899109ee13f46ad4455864a23a471b443f87ce0fa492e4435806e5d4a214c72f07110c3e0208af91082206c41c88c906160c3c963853b25a11096558886d1629106623e80f488273dc48018fa3201211b480343a5a4c20f4459c83a517dd0f461d5866884ff009c16a827e879b343c6798d12859b159499341ab8aae06ac0da4219a5265dda0d5ce9b2c8a1a6c10c82cd05be0b6c00c802103550d1e571838318950b3634d831105990b1614482c50ef50b360fc946b271a5914a5a938f106e399402382cd00ce0d1a002c0050ea10e26002937a86870014a944309800a20820e6c00503990c0600287f285ef001440f42bb800a244a133c005121d0966002890a83ff29c412441ab82a62a92067c9f11a09006e1c88988801b369cac44005801a00140678a131cb100360028dad003600140068f18803707fc00d40cf800a033c78085cb000a003400d8f19019a3c020d2c10f0046112402381aa800b001421e81a4800b00140d280430ac2157428088df04b10696002800d0036033c0d28ef10b96102421784c5086906ae34a971b0a923dfc24d41a5834a006c0d58da103ff043c75241af965e5c6a0d6c203289106ae0d28e43088621342b0855d1082238428041a5803606940674005801a006c06780051c0a38240d2c5cb019b111420440058036044c06681a5090e235400241a5819a00347048d75000a25040068e090ac2157420d8d56819b03346ca843f0ac234940668d95087e157c69384b1000903360068e091d4a006a002c55f0ac21574709843d019a14040028c0111b103362b0855d0a02157c2b088d911be232445184a90b0e0ffa006c00d034a10c413392b1113a0334a7b8de6834b3864066c1ab001901c60208226801b003478084370b8255f2006c00d019e172c204801a801b112c067800d098a3cec22a8daa801b006c06784a3001a01c42e584091c3255d421781a51b5901c600680711e01003603885610aba003446588ab11b623740d68e77019a14020d6c00d119622ac00d80cf0b9626b420440cd803610bc21c83151b41003603885630abe1584bd682f7095612a4006811b0b1619fc20c88b1115a1fbc46f8437019e15842ae84ff1c0a37dc2e595750e2e36546fd84d90622561c18e94cd1bd901c62b1855f0ac201c421881ad095612a400280cc835b158c2b088cb254e22ac45184110826160c289407180e25eb470c4071919622ac133401b803601c418081ae819b00342c395dd082501c615d81ad019a15fc2be801b07ee11e42338ab3001e175c0388dd0835f) (q (ReplayFast.packedGroup 6 0xab618182ad1b1248b44ec8e2a855b48ac037920103421292087c2ad085e112c2228fdb226601bc913921700ae09744b887f525621d8408742ad80de44cc2dc89a71fb613049108123051a2054900428d9a6612f2087c4c1244101be1ab806f2166131c156406f80de42f414683c680df05ac1579017021e008c0238357050242c484c8609086601bc6f89071085e0114bb4930705c60bb41d890a30366254c6268ff088670abc80b810f0a3e10ca229c44908a50abe15789a71efa41c4858803f0b7a0d5ca7b974b2ed22434450851b05c60c0c8518803022e1a6c84c8299282654bc2c985dd1ffe1b744a88eb68a5f5f9414343c7934e3df21abc357078e12960da81b286af42ec29790b306ae0a1485e842f050241c48589099008a2c7a1abc28506ad10ce023975b062a42d421984a486af14bc85990b9217a10f429f83570bde5d2c8384357a17210f42de83f911424c0498483568a7f14bc85990bd217216f421e83f9113e1f7c453884320e2266c843884d062a3df2297cf8b2a320ab615683e48a5755d42c9844b1d123af42654527854233e21bfc76f06490a364ee8c9721660a34157c43d21710a3664b90b3055e0dfc838828d2161147e22590b3085e1296838851b2e950d5e1409098855b42e4354830306361aa4392955283af1dac3b883248367075c1ab8b8b03662ebc156974486af0ac419341b3864e2cf40d984910be62e620ebc32703ae2eac0d984fb09f2149a193cb3d03661c1c9d342ad864e0ab45b9432783660d5c59e42ad855a11545c542ad8ac606ca0ebc1d7173206cc2f98b3c83af160c29741b383ae0d2c2528bb1036615b45d9808306de0dd41bb8b3d16e62d845c589330a8e224c5d58873005635f41568b530a3e2df20ebc1b3094a2ec42b68bb3167a15045c585471756150c1938b730de20d4c4998893111e21cc99794fd25da08a45a995c904e2075c88d4327976615045c58b3d0a562ecc5ad8543094a2ec40d9856d0a822e2c0418ab1133a4f44193896b0a7e14d45cc8d3919da2ed44f6880116a608f411d891926b2023446842ad894a06cc0a586f106a624cc156889304ae4db22a1c083036612942b6849e8a8325145d944a58562150c5cc854117160acc55881b305562cf45a9807d0949150e2a18489175115062a18ba91716150429f8489173114fe0d98bb309ee14fc5d545418a862ea432d8b8b03662ecc1a58489173213dc2a08baa8a870acc55881b317162ecc59e854300ee15349e8888f265e05ac1b78b732f1615822a6c34b06a6182c37c8b728a872ecc06d81b3130a0d2c295c3591b222d820d9cbb303662eba156cab117621efc5188ba8836706cc5d882ad0aba2e2a156c1b3055a15345d442ad8366156c5d58bb10f7e020c55881f3167a5e1c5b983532e9a28c444982572c7106ce59e8083156212442468b99175201f40d98b53055a2e2c18f8809252222fc44a852b06a6150a295c083156207cc06d83dd0a561e149f58baa836712345d4849117322cf40d982b1171506ce32a8083156201f454084e503662dca2afc4f92eed15764a285648a5f2e2c2978b8b0aba2ecc2af855a8abb2e2c2ae856386be2cf22aec7bb0e0e020c55881f307ba225c462855d0816106c2b18ba91cf22ec22aec7bb01062ac40f983dd112e240c2ae8baf2736008c0aa95a929761e8c0ac89a30abe2ec49e9853513da11342628403080a4e9425986190ae5160e1588bb1135615965d985ef167914be59e852f06960d7c5d9853f895e156a297c0831562022403b852b175252ac20d87a32be2020c55881f30a562ea429783dd112e203c0aa853f11f203545a984852b92268cb04455f89222ebc0aa816b02ce4d841a58203171625ac5c5834b133a157c3d18eef0ac652ea2afc491273605544ce853528a227b431c855f0db21b2cae18f2706f1158e5d987bb01062ac40f983dd112e2314205841b175250ac2b0c2ab16a5157e3e2812f08062d0a2aec08315621574246849117522e642af852b00fa2cf22afc34b06aa35bc5b9455d94f22ec42ae84870bda2e622aec08315620d2c10281551752559c295455b9762153c2a3ca450816020c5588155175e156c5d4934b0a8e2e622adc1f30f7e036c3268e7920aa4cf44638899143e51941a5875f0c7e2ed22a7d7a50dee1cca2a6c48717322ec42a3c5f11679150ebc38b728a831bdc24687cb175e0c944b59437163a27b229fc52b17525dec297c7bf0f822ec42468bae8a5707cc06d8a31267e26c43c28809176622fca368a448a4f2ebc2488b988a3f09c418e95c904522faca7e8a451755140e3dd80db1b8513ae0e78598897b131c25e825b231d12f626384eb0a0612f4a0f44eb898e1c9427545038e26503a275c6a922360c1c18d8ca6897b094494e446984a245c222ac20302a634ea1c5c5b504ba1f8215ec5d10979091612b8a6283871c3c020830b15f2517441f858b1272092a0d7c8fb120221f494881c3071503c606c80fa80d735cc79c400d801a1f2c38382b310620aac33a8281056206bc03580f1048a528c9e3915914a6284415e8f2b01d2121422a846913123252234cf1719de133a22ac023009636c441181fc857b284424d850d0a920af401485331fa244f48e985a30165091603582851e9503c603581af05020a1400687cb056603c4609844d0806) (ReplayFast.packedGroup 6 0x112c24d84470896058c01180491dea1a542a4824f0e86362c2b480630122051c0598309093a30e433a867d0f42130400d818f15460c6423284bd086e325228fd5770e49111e024844b254a172c1e44309889655b42e583c9088e0124184851b82c6020c2fe44bda48e44dc4a6923e88cb44f492b894d2499111eaba865b2cfa4eba21fc5bf1de510c6059968905fe279a1e4c31b1be61c943f542e98166472417f82e922290e1e3d1869d09090dfe42887d30a210c2697582f180d2119215ac2f1194d0aa60599285087a1afa081c1030b410a2e38b969484ff110c1c5424588860912133c8c504cd088e02880530611085e3b4837e842306d47b281b281bb10c406e93dd29ed069610184551eb2520207bc089011a2a2205ec1f712ee2e4202dc0bd044603dc0d29223081210bc02d41a5817a47ec1429225225a1d7c0d2804100dd069689680bd050246c414292251b0a24a442185bf23f6044c113405b934e3f6407b80bd050246c414292250c1247ec086912d0446102426384c100b6111c0379227243a19ac9098f6f26221d6c2f440f7a3f644b425e89a71fb202f4086842f19c6526205ec9a71fb2045c07b8283225a48942df91fb209e269c7ec80bd00920844a4c806f2fca0feca0f81a4817b016c335912d01ee0a0c91285bf209e00f410b941f05161fdc3039219017a18da10bc05b055619ac07b8283244a085c896904f007a269c7ec822300ce504ca97859d0b3e3d9c13f882d12f60b7c90c82e3119d0a2e896917f283e51343ec4211a25a269c7ec804909790696420880500de0c140ce8817002215c207bc9a71fb2045c8d8912d0b72069407b867b00b503de82792250c1244b401e89a71fb24c243fb8921283e4ab403394c51b160a24904961701ed0696335805a81ef5264548405b80b610bc24e80bd8446269c7ec842f2ada4824974846f293211e490c80bd244a0a14141904f236247ec5bd95a112c222f41bd880707920b1a05ec9a71fb244b4303828b08ae57fc04981a5209d016e05e920900b603dc2db848708de4ba41ff889d114e228495892b3100e4c0428d92192b4246c41418281244a4b7c82740f7817a4824974805b093a124c91285b701ee0ffc30388a7260e201c10891b10502578482791fb076239b2108d20925d21c441448ee881ef016c05e920901ee16f497483ff11424c0444e92b107ce269c7ec8ed12432146c24e8637089246c490982110c120e1c2e8866f0cda20d4154867f087e147c15a87cd0faa3eb45188d088a3f18dc02d89a71fb2005400f802100ce28f45398ee8856b016c01189a704460ad47748f592a3d0ad611482b5283a3eb46348a31054e342221fc9172c8e3544027843f22fd146e4d38fd908de11e424392132c8e45fc03393af087f1f3415a40f78b7a4ba41ff88a1260234ac9848a27236248642438636817b269c7ec82232ae9016e4d38fd9094203dc91286b7242617441119575241216dc24f846f087e526489695e12c2a53dca0f889d113e228403392b10fbe4c0448b84110016016c28d866f0bde02f458a8d692ef60ad43e78d04817b53dc4509301114e201c4528045041a16dc4d397450a3e36148d88281209e47ec38680bd03461bea28fc66d0cde269c7ec806705c6088c768874f0c5620bc33f872d0dd21ab412c922711f61b74bbb82b50f9e2bfa28dcb171ace17d43298632897b044caf0432787021132154c6e10e5a1aac3d782592be503de07b801c82270c1403740f7822e03dc089904f064e0aa425e851b03690c9e08b80f7064e0aa425e4327a09e0acc28d9223064e068c8fd451b9d42131c260922500de489c90e95a523f512f68278fd9089a4824b0b886922fd1296a908319194d11a60228a4c8867010c02088ea87130814a24430f8f860caa15dc27103b9017e02f8439146a25c2157ccbb15f1041608280a11d01006e171801b06050ab61f087d6851b0c1418383e484eb175c226424b8bea246c28342379b6a060c33c411f84ea0ada087c11f021e40a4087844b2a321c941e5885c821f047c225806f046e131c14684c12aea088c0878af90b62389c826852b055908de225823704965464265424b846e01bc08f844b022e32342289051209a0c3cabb810e846f01bc020811f0896045c64684c5021e170c1858237128e20fc49c824b20a21d6472a86b48497112c26289470812088c1858743107e24e438789d90d6908de22584c50e86414c8c18a210812174c10f883b04461f7ca76877d0bee485433592ff10ce128208fc06f08960abc262810f08660c2c2e184c1022e32343a18469128e20e4420883f10764a6c40d89390fbe047c70b819f032e3b5c8c08de92016488c2e9824b0b461ad42fb8f550d061a043aa866d07120aec02c8877065e08da234c30b00762884914821f033e27ba219c2af098202d454789a903650abeabb82ae87db16fc6fc435799ae11a2157c4cb2aea112c157810f022e323403782230e4a0d5c895828d078f1c3c61043578e4a55d4111844b0b760fb4342894d079643cc6968a770ba610dc89381bd25fe44a42378607117657fa157c44b022e32343a1806f243e55dc08791311442389c57c42ad889601041858227051a20ec71387df24221c3c3be410f821e48ac0379201034212944d38fdb022e043c225806f226601041568db12435))) (q (ReplayFast.packedGroup 6 0x513c65b82bf1ea2323c601834f01f6030c66a80b501062c1401187ad273e03444a5869500ee03f44058873144a35f468742bf8a920afc647928f03f254cc68c8c03291e05fc30b84bb8be633da15fc54903f24ef40da855714ea523c0bf861719ee300c15f83b78be6346215fd48f26c2093c0bf86170b5607e4a27844717d6169a0acc49f1a2e1282065c0cb2b8904267c4825d20f903ee0118a86813f0afc0a293b4803b0a9c31281f9273e185c800894b02c206c4730836b2a5e03440118089005e06a40f48077016a10bc00e82b1128a112c22484830aaa027c084855727c2046c0fc81e901aa14d41b5837106960f3c2a481910e9253dcba580b3114e228c18382ed1116237c1f083e509764a7c0ac84c30e0a1bfc1928a110e560dec1db80fb0f661ec453e8d8281f71524041863d0c7e03ec2838c6f0c8e332a31fcacf16622bc459290950cda037a31ec63d0c7e17bc5778b2315ae13e4323c22b212118fe2f78b2c8c7b03ec07e880b10e618f42f78d7a8c7b52cc2f78cc88213027c2aa86251296112c0fc939f0c2e40040b081b106d654bc0d481e901aa020c03b80b5056225142a4826d0a6a0422136c7ab060a2712084cc37158a03ec60e409f8aaa252c312844b003a4f84800816103f206c49cf8617035207a4730848302121124237836b2a5e03440118089005e046c1b8842f03220f84140809f0c7a09b43a490788c7b008c4c484c31a8909b6508837b0e922584836409fa21a45149b8914b237a451c87b8a11013e591c1bd884f04d915564a58625089600740fc939f200206c430b844901a2008c044802f085e0ac44a285350a920dc404180b50aaa4f841b5952f023606440ac863d2ed23f3c3d5463da7c218f49d1896320f918f64b191488c7317bc6574625856218662a48510803b07e41588083003a184c0428bbd192e51ca309c083003a0dfa20cd39b1e4e12ccae18403025d0f060fa83c08213042420c433984b6314a086c10d182507660ec83388bff1bd43934467802e119a295cc310a550c3e365830e867f0cfc0d54435808a10d208bc1172eb517de31e86608b43076c2d045738ae612822f4c0231515175e0b088588bab1f244e345c987d22f5a047c56d011d001633780048b870f3c6c045c19d4628821f1c61d07c516ee0a98ad88b6b324c7e845ad80461e7a2d1c4731c0d16860e7882686830b2c1a04451833a11422c7c06f04b6095483543458b1e0d122ccc0f726b1163e38086d68b171aa43d880050dbe1c7a2c3c33f10e9160ea6c81ab22ed15fe6c58065272d0bf615882fd02d6043caba92cf0b960c6a17ecf8b05f915f616297668ae3541466842fd85fa1c922b4cea10acb19ec288446d88da1c7a27ac9f31631119e01380a514e50b7e23c849b08ce2acc2bf857d001e3742118c10d2e363bd42258073821a5c6c77a842f182608c40399769021a5c6c04980a31dea007411895b31b96304c039920d014a470493284f521ae48e442991df0d4a48e486b81b3034249bc261831b05be06dc9bc845512b513d686b8f6124d101ce086801d05f20bfc03990d685f301bc18291fe84630434b8d8ef5085e02946098dcb016a08c48d7806f00820be41718305061606cc8fb91ab24020ba48f989bf034a4c1c2b28a9085f30434b8d8ef5085e5da40868dcb18265c6c11880a500de01042df8227107a4c0441c92ad240a46b40d98db923e50a2e17f82f9016508c6086971b1dea08c412d8ae084630434b8d8ef508920434b8d8ef5085e02940498c131b960a2c103934304610a2e12d80b321aa434417c8717169108c612d91bd085e0bfc020856904620a2413584f5051646ea118c20710761f7c02082ff04b616fc21787990ae21c5c1189695232d15c610388392562096c92e919b1ede11bc33582b710a2127a2b4c207107e21ec17f825b063a11541b0871709ea497414494851edd15965bc87b116a101ce17f82f900e5101e2db84068ac739a483341e783ce5824143434d97b22ff41a68be88abb246452b455b8052153613882868a8f1f2c9f2424b86fe0ada01dcc310a5649fc225803b186214ac01890370e4900ee618852b24fe112c93f81170076092c24e403b986214ac93f95750d9e00c42ae802324fe024420f855b049630c4295836f06ea132caba84a10b26165c2bf93f72fa64e245f294910a8e153401d9033086e15862698d248abb045c93f455b986214ac93f824b0982112c08b853faf2e1282125cc310a5649fc12586570a7e008c719424ba4fe0dbc618852b06ea14fc9c487cb056619ac01887070896024497597cf153e058caba85fd0b620bc424d856d2f2e13042a3854d206610dc2e8824a807741ec01d90308a9b40bc01d90768a8f010401e90212026407c80a8a1b2039150e5718b8709ee2b7a2a0c1f307aa225c407933f11f2311a29fc2b30cb2112c64697cf131514ae80d902d007641d225ec1f307b5119633d8e0287b71ed41ed89e8888f045c184824f1dea11946718d7f2eb61f9c22389c527c23e14018930b113a229c45092b3100e5892232c0b302c2058c08b8309049e169c4e293e11d06010c1ff889d256211946f8850d009e56f2232c04307fe228498088a7100e22749598f85050e1f9c12992df0c26111c31b86251cbd111e89c825123150c261278d352235093eabb80830612) (q (ReplayFast.packedGroup 6 0x9c47234543849e2e0a29fc08303f9147e6088bfb223a3204a1c450d8ea6054224ccd6909322c52272cd6b29fe2c6a257c1f5291a4cfa161ccfb0586350a24ccc6d13610d3628f834d02ca1f2c2ff8725095e0acc24d802309d60244367855c869b059424d860b0e4a524426190010f9617fc3928023069a197c4b7434d877a15620b2c57f09220acc246850d11ce0acc102848d069a019c0b28299048613ac53f434d8922081424c84e5056214fc2a189490da64164707825b0699150e9679531290514fe27282b10e4a148e18d92ce8a1346748ef888321ad13962bf849929320aac1598491091a0ac403b84e51a5a2c2c67887bb136228c406c8c5c89cb15fc24c94990566124424682b100ee252424fcb0b1a4633c462d90610caa139224cc491040a1234bb78908892b21fca6e855888d707cc3ee43998e160962183c4431df10ba6560943915990b9698686a7107e163478141e983b202b40f442d78dc610ac2ed941485871894a0c8ba4857717442e9919684f7148c2ac41bf8882497a0afc5b921f5054617482e500de0c14177911281df020c24f40658106019401d853e80cb01941bb8375010a054401d979701061c1c222844b01de4f1cb1597711e46057c0428989056e19cc2ad8ea682bf020c0fe877a81df020c01d8065088a112c0ee815f02ce29140a7871d0e360604354936106ee0dd4042834b02a24eb4bcb8023080a127c3b68665133203bc0fe861d259236f4076855b04521cac4f681bf1ad650e415d41bf930e0aea0afc71b16190196032816b01f6362a032c08302d205ac032898c82a300ec3c3944f02a21c941ba955e82a3513c3699480807700ec0e98786807705440628e2506ea00ec1b780830046057c5f294810b4a165c0df962b1e2255d466785590ef6151c0b384a1080a117c57b415f82be131c13d42bb8366341465a8d011a1621e4a65427b9c4a03140e793c705760e6a0afc1511c4a0dd401d836f06ee0d2c29a82d905b62bec010859f037e058c10295f900525d7cbb541519c4a0dd401d836f03f2030c3c38afa818b0544010814f1b164d4c0a88019098e00ec3e58e2506ea021438f86f30042362c0a7802706de2684062848902be27ac2ac415f9c4a0dd401d93c706de26dc31b89f6818b131c9e3803b1c4a0dd4b158e1b1b16505c1b781b72f4a0ddc042834b0a6a126c37e92a5090a1654235830f02be2f644cf80c50929057e1a584a727c616d42998307024905463e5803b1c4a0dbc1ba815e8077389426380851e96008c71284c702a21f2c042800d06de13049e3803b088a112c202840326c2505c78882c30d5a09ec14342c38556456201dce2506ea131c0a887cb278e00ec102854906de0ddc4c48bd905864d841cc8dc709310b0e4ad824e8077020c71283750ed2131c0a8800d00761f2cbc084c106ee0d2c29a849b13122f644c9854300fa0b0c0fc94751b1617f417842c38ab21424bfd80290eaa0b0c7f58a831fc50546712878b0a361e2c2608e25278e1da4041802326c205440e881f9040a04cc250849f05ae1c642d78e25010a3d2a2d7c083093e12843c593c7098218f40de8e2500461564201865f0b5e08fc0ee47199c361f0c2ac84052cc90b5e9e3837706ea02144c48bd903ba19a43b741519c4a0dd41bb93c7010a020c0b38719093e26245ec815103ba19a416b876f980e12620a8c0830f16054444281fc82a34f1c0b381510ed2386c3e180830f1606f438c849f09424d840118405133203b4b2847199c4a0dbc9e393610f1606f404280830e0e15243e6876f03fa371c7578ffb00761c64528478b8ed21dec4c4876e8f0f020c0ed9417089601243d2477b81063164250844b282d1dbe3e682050a923894042837506ee4f1c5ec836f180e256c12793611b8e5d7a3b4c4c72c551b8601380170dc11a9e3ad86a68ecb14d46b893ef1ac5187e30f8ede8ebb1c6c38e97290c3a392a3aac02901650cd619a948085bf10bc16f8f168ea31424b568a0d0a722d2a3a6c96b1ad51d262f685f118411d1e0938a588e6716fc11340c5818a2f0208ac33307be0f8408a4713898a0c62386c3332a5d1c162218148842f085cbff426f86f609ba380c43b1d19063e04887a51dea063a37fc435044d1bde3a682868dc309cc53946d7875e0f6a35bc083093902ee01b80ba8d5b008c03a869502651aae3e893908d4f16fc8b0469d83e607bc55b4433886641d2348d46b0acd1a065f596490f2d108e21183788cf34c644764097840a025a320c15526950b0e014824e838b174c16140858ad2259c33d8085038a19042b482051d42020ca0d9715254a325c5e19417002a10ac813467795522b3429e8ad08ce3400456a86710d96224455046718d963942334c2712b9104b6096831883370224046819a8cc351040d94659853e29fc0ff465783b65162210cbdd157610845e446539d124d646f246478622299231fc3df0721161e36c85868c7b1bcc353462599f60ebc5d2461789fa108606c84208b5716eca974555831e003a12fc25f04ae0cc2283c273106e32e225dc54918060afc01180d101921a542aa82ab097612249a980f58106008c34a808901ea2a9225dc5490a0e12ec68c45558a920afc04180230192034434a82b720fe33dc24f80f3154a02249a945078106152428384a1001a0afa283c54903f2) (ReplayFast.packedGroup 6 0x313a0d3c29902ba1a4c15b8ca707be1f3c1b68db50bb202b20aec2990d260adc1b283df07c234742ec81e881ff16e442695471ed5028e059834b1fca0f2419c84c71fb901ce05982ff008245b4ba8883b0fbe16fc0ea81df1fd63f742e584091fca11147ef87170ef901ae3e2867b00d60aac12080ff0a6a02d41598073098e56ccac48497056200340d380a316ee0e0420185e902ba23044c48ca719120d7c4b587bb17022b8ca128c4a834f124403540a381fe090403982b32b12362c158853502d60d2cbb5407380d61224155824101fe14d405a82b30cd6069c039810d2e36059405280a305624de40068c2117ea07dc3dc857912024a445e78aa917ee2b041d082e880e7069c02387c500d610bc155824101fe1d3c15995b32b1204346e5971b00e6029439082cd0b5619740ae88c0859b19ec335858f0e461704021862e834f0c9c035c0ff0aa201aa0aec2cd04861dac7cb406b84820accac4806b0db20c6c12086d9092e0acc3e282b1001a38fcad98367084501ae6f880ff0a960acc158800d067e0aac12080ff0a6a02d40d3834706b602f403583b706ba300c0ae8ac0876f34640ae8b0686b70d641ad8c20868f329c1db835f17ba13f421041a785660ac4006833f0556090407f8535016a069c65383b712d61eec1a343b7817a323c5ae815d15b5069e15982b1001a0cfc155824101fe14d405a81a7076e2b042f98b06876f0acc05a8241067e003415880ff0a6a0aac0d3806b017a05741db8c0282bb057461086171795057603e80fd10124a4447289010aea15e427e84f70f0634541e681770a2e05742518a4a80d72e5459c8b91155e13f403e806a834f25ac0d38b4516ae2ad45df807d1c89069e4b5897707560f5444b882b2642069c0bb8b26867f090415995891be219ec3e28241056605b400695b31c7e0ac40b58a991f261b6421142418aae03fe07f90010cf6492439f946b056656ccac4824107020cfc6c594bb14ad0cfe07f816a84830accac480ff1be205aa07fc67b0efe1b6433d8b410efe0acc12082b105560434ad9800d0696492439f86a90e821f1434b946b016a2a6446089d12caa259c6df833f2c820b1c8888d630be605b424480ff25090cfeb1e80c7194e44445c08c7f03ee3dca120c67b0efe0034348946b00460cfc9c6964501a20ac41ed8a9911da2a9412095c287b719ecb7c40ff89ea272c0f983d5112e203ca258c6301fd0b0e33d8741249105b61588cf1011f020c585808f12ce0b0c04783cf02da0d9c64d836f1a5a34bc64a86b103e61f449c887a10a6a0f6c69342c38a92023e0478d2882db023c0b6848d1a5105b60a9849b040a05940b6408f8586400404742c389f225ac29a82c3079e19ec04180230a3e14dc1b38e6b0f8a15b42c883250c461cfc31d45378f8a19ec2c18675064a1cec0a993530122274418a81b48a3f13e44b58535058619eca35408f89f25d144b58535058619eca3595830a6a1f1433d941516820c9439f808f1b7e3a1c36a82fd099d13e61e7834b2b06412a161c2c3201a15b4ba285b508b60b0c0a993531a5e25ac29b85351b7e320cb918d268587147c69794410ada0f3c82582c312d65d1427c8a8d294e2e7228fc5b5069634bca20856d201a560c1e7851f06a62dc22dac00d1a5e15b41e7896b0a6a16d4b9190348b6b25ac29b8d268b5f259c24d44ab8b7216cc8a0445d8cf6155c924443985325d7c60f43978e7e152c15ec847010a5c1a125c0831d420af433d808504950af604182a1057a020c23242bd8cf6021415e8781072e55bc362831a872f02141cb42bd9d4202142ef8beb0dc60af41cbc5c706350af6042867b13ae12843e6867b275d0abe04280831d42346a122c67b056e049e042861281a70abc2c6845c81370c74069405f849e017c8a0808502d5017e89e824f1f32110c04d84c700be026c2e584090b5d026e04d913b22861a1489e824f1f3202cc2da8123057a44da04dc09b098a16d204dc4c5226e44f42d9824f1f3202cc01a83972246130489f843900be18a48a189750efe49f43ac82451a8e445487a97f314c9017e314913d049e3e642d984ab205600cc2fe8445226e0e5c04191230c4a212442a860b0cd618f430e824f1f3240ac019913d09a6017c14382b7022a44549df8213024e44e404d85c880bf44f41278f9921ea5d7c02f80b28c7b0a24a62823522160a6487a46258bfa093c2229137227a3e6445787610c3b130489d460b888a44dc2fe85d10b6610bc48e85f5098e25d22fec5af095710bc22291370bfa44fc89e824f1f3202cc01a860b2286131489d812309a61d844e188b1115a207495381390a7212aa305d13d0b66093c7cc80b3006a0e5c891913f0d521c3c3ac824524fa132c87a911502621a941998a65050226f417184bf0d6a1344bd3893a8bfb174489e824f1f32131c8a184c1016628ec89d45b5a28644f41278f9901660f24122927d21ea4ce488a45af836a5a240d9457f8afe00fc2da96550b5d16d605a8229050e098414c8c6701062c5c06c829110be203c08081ed03ea06cc2a48d668b5f19f433a83f71fbe235c6868a9122d6181c3048fe11f7e25ecb0482990d26472a2bfc5b3088253e4994889d114e228495888432602213488597e5226e57f42378637262a44e22aec42f1da6235a1c6c163171e0e3472345478536))))) (q (q (q (ReplayFast.packedGroup 6 0x23e14482832356008c0db823d1ebe218c8fb4073816601042dc83ff114e210c184826480c348e419c91fe808b093c04284ab24724504022843d07fe229c42180611f0a0992030c0852282093c91c804507fe229c421864723ae0bccabd403f81660014127803f0246018404284ab24724504022843d07fe227495692b102de23240478073248a174406e84d323ae105c25683110d361c3426d800b0b1a365c144826f2371023e1278085247210f48a08f852e9501ce042933917d6026c8eb406181660014127803f0246018438b8073226a16dc021840721ea10f41ff88a311be4dcc282913709a230f2039c5b904b6368a030c005049e02cc01f91ff224602cc002824f23e637f4a7b88a71086227495880410b72048c04182850506411c82f94df23560c2417980612b1630f48fa84d3082211bc232403fa49e48cc89d8085067247e2002c0051fba00fc7f480851fae45ac7cc85b901660f246d184c502463f8a01fc073042200147ee808f0cd63f940418f990146131c24e80b31fd602744a3853310724acc01f40a3800a3f74263842f1fca3fac04e80b2811f3f940028fdd011e1c3c2638fea811f3f94047834b00e618a47cc80051fba3dac041843f2ebe094405180e3050e10e415b869307c20932071d75f000a3f7433e84c7020a1c7c7df82990d25028e0418b191ada0ac41558d090b3631a2047cf9900e63dac7eb916b0e2e10fa002c0051f3100fe0398f6b08de11e4090400580e63dac01f916b2ebe02147f4857f22d602147f480052ebe01cc7b580830cd6023c7df8299056e045406f8fcc807f01cc07f8841114a3dac01f81b91fc901ce0398fe501463f7407180fd085e54641e38fea81fb038c0518fdd1fca3e642dc807318421c3c7f595190166111426296771fbe3f8c41c84d325623064491958b1f5d038e0518fdd1f3245acbaf80fd0009028e7f282851fd20a047df86091f3216e403983f7008a10f40718fe101463f9c54883ff260e19ac3ac93af1fd611344b98fc081c710f402283f70c1228cc3888a912ebe0a2433583f5275d028e7f2843d05023e640538edb0166028c04e8fd71fd65da4ba582e305e65d7c7e6869b066627da04ecf99061600140e1407380e63e6404e975f000a0a041718fe501660c2c1798feb1f9a038c99c8ff52dc23f7c226813d0ac23f8a04ec0b300e602147f485b31f3259dc41d87df001a1c1c0418fe50efa3f7c04e842f2dc204fc20484a10096172cbe995092b120c8a04ec073010a3fa42d987071f3259dc41d87df0efa3f7c02094610bf63ebc04e97e51f7d04fe0068083085e5b8468f84c727ee154cac495ce813b01cc0428fe90b661c1c7cc967710761f7c3be8fdf001a307c41c92ad0ba617947d781c32c2e2fac7f582890df21c74431813e80e71c947cc8073013a10bc0068083093a1284240847f14ba21443718a0880e73f5c8b687070166028c02082ff1fce5a540398fdf1fd2171c066916e827f13b47f04121abfe3f82082cf992ebe45ac3148261000a0a1c07ec0e31fd60c2c05940e380960b8c04184c7016604141798fcd0d363bfc5d181f92b65037e17980b2811f02d43148261050d00160418f9922d65d7c002808f01be0a2414c8fbf01fa038c0428fe9268a3dac30485b9044e20e442092ad103609ac00880930382064409f80b281fb02147f485b91fba0114abd868d10823f84452855d07fd037e0428fe91f3216e4041869301be3dac9e7883d26024c547f081210cfa19d4192808501fa0a1a090c08502ba0a1a06fd617013a45bc06f801f06ce090a06fc08312960702047c005011e329204ec5331fc9023ebaf8f9922da45ac0428005013a585c34980830562023c6218ad30a8212242468c45189614ccba2408f9f320ac433a867d064a021412885b922da020c06f8adb0242003465383790be60f5c0478897092252ec4818ae30c92098a090cfe91f323dac143803d1d0a3f8407ecc79277d037e06c80df01fa23e408080b503da07d415f8b5c81bf0364404820b265e0a4476a826119160a1c244800d190e17cc653409d9fd20a2414c8fbf268a0aac0418ae5054e03f42358c90800b45ac0428fe91f3209442dc975f22da020c33585f10cda19bc2f385ef034e3efc4ef80df05120a8404e8ca703aa00140908c2f000e3f841f383e91fba06f47ef4005810a3fa4337866d0b72367412c872b1b7a3fac6038683000a283c00341d58106202444780fd26aa0a9c56d41218d161a247e68a651fc502768b5916d2ebe3e642dc82510cd617c40428fe90cda19bc2f385ef01be0a2404181a713be3dac7df809d06d22fac7ef83e90242001e304820d106a20cc41c8857000e1cca090c1d502423f320eac3691f7e0c440598feb14be4eec3428fdd1fc23f8c0fe9571278e5372090c6870da63faa04ec289010602147f4866b034e277c7df8d9d054e027418e83331f9a0754090868f0d160962090c0b30082048443241d58106202444780fd26aa2c1a04ec0851fd218241068d9d17d63f7c1f481d510724ab4958883504d609a4431800b013a1cd420b84150dd2099c23a41d5810a07547f440df810602147f48f99034e3efc304820d2c2e08bc7ef811507c23f34194837306ca090c8ac804f0e56037c41c81d58e66038e02080b281bf0fa49588835082e105434580df01c6) (q (ReplayFast.packedGroup 6 0x112422580ef1eb213ac5fe8d0700ee2d5468281f514fe348465a8b6d18ae199c3c086e101da113c23093891a06167c2ee89cd05d6272c26487ad2a1a1562175cb5503ea016c8a9948311f61eb4a8688e50366502468542e78f722d544d3856e855f06345aa9341073650fc62b4209963a42b20f3c19b263d077e2b3835c83b31b2c4828f4a8353058c03240f5811a03d20c1cc0509dd025e2a4809682ff07440ec417d85c604a209dc5691f25033e3a780ce81e3097438040eb885e01a2062c36703f207646da823703b62752034c619008b01a4006928f26a601a4006948f030603ac0fc94e501861f2c02280c508fe152433a8deb0936144c38d875d098636f49b28485269e3a22034c04503f201a4210894a80d3523c0c18549001e4a3c0fc93bd09360d9c022853505620d2c0f3877326c201a42c385352ed6548c4b5926680d30d2c223976a801f01140fc80f100d201ac0d4800f0276053c0aa842b0b26167c94f8409195904ee078806926a6152424d8161008e3dfa034c0f1056215242b481f9277a03ac947947500d22a64a60813b0a5e19e209dc1f91496564c215859f069103c62a4849b0cb603c409d948f0cae1654aba9360827703c402281f9009610847e940f185620de42a4849b0cb607e4078948f29ca03ac0bf8657090a188422e94791b7e5222078c04502a607e42109352808b06d4ab2817d08c60114033894a808b55942a481b5093605f432d8463008a0bc44424045aaca5914078854909ca0dbc0da806b01a2126c0be817f08f24a0c03a85950b4a51e4ab6804481e306d40069565030605f40da806b016a591410482b1069615242b481f903220de417182ab08c6252c24d841500ee320c18a82f10a36195c2d28e65027633746058447055e0b9c62a8cf501e2077a173c3b91a5d0abe2a482af097504ee2d380611c1e04ec739850900824b0c39942af99ba0e0a10cc67d09fd08260fc94b48403003418341ffa6be1e9a0fbc2192c6902f617381f7086602f2094cea103fe021439281290cf60bac64c41ff810a184c0ff87750ad107fe33d94630b8e19ec04285692ade544c7508a5d03fe080435b41ff8cf628aa094c56904120abc09482dd0b3e021410281fe84130abc09482d90ad219ec2498209145619a435b41ffa7124d640ff420984120cf2094c1291d4202149cb8564855f3a842b48205055d0cf604287d526450abe157833d010a05a2157c085087108f611e8a2a805b00b4bbb424b84960aba277c05f2269040e04d9495020513b66f7949b26a113961b3900085b70b6416d80212c250bde1e280d905ed1146228911a88d30a84515443580d6043436c8e7f035628ac3658379047a0d742fb930f0a2110ce0f984ee884b0d941538242854b2d04212426388d210d421941ab8db201ac1318a2b035604341ef944884c70a9c13181ab050204341bc8a450d921af4a0b8beb058a0a9226dc2ed214d098e0d5809700d605620d5c0850d9606ac06880c909b60a9c1bc81f91e3e08ec14f826289b701ac00e8a2a860f05b454c415d8e1e0f94807916300820c1c52d91a52c2e49ca041c08302b9008e01186ba8707020c1c1449981061262259c08309c9127e041849e895b020c34e418f8106063a0e0c083038112860118598893b020c33b447f810619c223ac0830a0d1066011841880eb008c03a415981060562235c0830ed902f604180bc88cb020cb5040f7804603da08fc083023d103e041840e88c7008c4ed443f810632e221cc0831a3510960118eaa8843020c3ca441f80463fc220bc023154910560418e3e880f008c30a440380462bd21fac08314110246041809087d3008c6a043e78046175a1edc08308490f5e0118e34879b008c88c43c9810631621e3c0830ae50b3e01182ce876f008c20f43738046396a1b4c0231b3d0d8e0418b6a86c3020c700435d8046570a1a3c02328a50cfe04196728673020c5554329810621c2191c0230d410c2601190fc85ff008c36042e980462662173c08312ed0b360118462857f008c46841cb8106072a15bc0830f490ace0418aea84df020c556426b804612ca133c0832cad099601187f084c7008c377424d80461bb2122c0230d2909060418ade845f020c571402f804600ba10bc083159108460418ac4841b020c55e420b81062aa2103c083158107f60418abe83d3020c56341df81062bf20eac0831585070e0418b0a834f020c58a417b81062c620afc083159904fe0418b108247020c56e412181062b42082c083163503fe0418aca81fb357c0bd8ce081c727ec6c240dd800a097402f40a3984e2cfc61588c317fd0276c0082f481371d4461a8a0d1865023e188881880e753bc2984061ad2e10f42c0404585624bac0318b8f010602441bc8dbf0a4100fe002824f016600fc02280612246450489a8043087a101c87a80b3049e44d402185b707fe227495680230506026c885828900e608f47af8863227101ce04d829f0a4e019c33d824913a6177410b40618166011434c824f0b720104030807323e61c5c12d82ff040e0d8c41c8841107e20ec956881b10f61f7c1b0877d063a48bc5f591870ba60b9c0af91cf02620b841bd82850506415c8d99377284204ea039c0b3008216e421e833907fe227445392ad108601cc04d808f02a255ea04dc0830489023e04782e32af5) (ReplayFast.packedGroup 6 0x112490181af08de0a1c01e863723e64814ac283fa835f174402d806f082257fc26884d3240a481c28e84c31eee483c39283172861062e037912510860fec8f9418980b601bc8f99125007a02d404c920d0b720fec1438839108220f495892b3100a4c0496f920508a618dc328940b240611bc90385d12b1902668928285050641248d6803d013205f48f9931710822014060828520920674037410f821e05aa0c3c1132ed106165238c1b030e5fea0b9ce79118e21842f78cc5054e4c74634414580a60154a7840edabfe3fba019cd2d197a348c6058fa1111e4cbc15590ef18b500b632985db0e4d004e0768d070026123467f802d0f42340a016c0cf19e200b4680840d16aa036c5fe807d002615240d98b79267e202445f84770f1a05dc180814b006632d2076c0cf19e217c45fe40cf97fa004c2488d07019e17bc68440cf802612440678ccd1a16341c2a481b316f200b46808b550f9a5e1c2438cb519fe0f0c0a586f101b619343228d0302ee10a2067c9670025032e3d7872f0a761d8c4aa866d04b1015ea4d82fe80675e1c2f98d08805b004c2a78d0917fa495400984910bde341a009c0571a0a032c68487b917fa00cc009848919fe2d540768367196a1b9c0678d012542052c016856f29ea097a067c03300ae033c9b08b551a0a004c0768367196a032c68487b917fa122467f81f502aa5bec0a2857911f64cbc877850e828b14d4a2889f4819f015c2b4803316aa341400980ed2d22032c68487b9091233fc0fa807708961124046933f0ade103c94889cb1a16240416680cf288d03b60198d05019634243dc8013091233fc5aa81f505ce05ac4e58077089240040aa933f0366268c9488d0312023d0202bcd05019634243dc80330026122467f8b5503ea015c03b8449267e15bc94889cb120205546df857913460de480089f480af05ac0658033132a06cc6828d090f722ff4009848919fe2d5402b92a1005a15bc12b88fb265e3b5428740578026032c54c8c891a0a00cc20c94a700ad032e00982ab002600cc2448cff16aa34140fa8c5701963b5442d885f10e6203c462933f285601dc205844d148a0bf4680834b06de53f465a40cb84522d6c98940579a164a349eb8d02805b2d546828f3901da3422009c0ef0066032c68486411a0234145aa8d070f7a07d402b857b11fe21cc0168c5700260dd41b78c89196a052c0a240138066004c0b540cb9a0e17bc5fe40578066004c0168c571a0a341c3de8b5503ea032c4e581552df606cc077841b00ae56a43c089a30af2128c2278d030a2a23ea065c0ef0066004c0168c571a0a341c3de8b5503ea190468097f3191205cc65a814b019615e447f88730289032e0198535019505ce019801306de05aa0a2cbfd0de20d3c6be833119a208a433440338a2233c45aa803303b2342c68281f502b206cca65890125222ff403e8145020105660229000806734145aa8cf11a122ff401983c0828b036428740ed96aa34140fa8569176e15d46858535041100ce06c8c5705561442016cd070c9e2d5406c8d0503ea28fc521803322a600b4abf81f711f651142d98511265e21f421781448067341c3278b5501b20a2468287bd03ea28fc521803300ee03bc288842f01da015c2bc94d52bee23eca2285b3265e21f40a2d34d12b2174c099c055015503b6b7d816b03ba272a019c0331a0e2d5468281f5125a387c29a8cff0a22032e0d880579a0a15a444389f5061e272c0aa841b134500ce2058057006603ba02bcb55148628fc6828d0700ae102c0fc843719e2004cb7d89cb00ca113202bc0d903ea454c016957f03ee23eca2280570b66174421d932f10fa02ac9a6403388de2d5406c8d051a0e07d40769153005a07dca228033019503b66838d050ad22d540768707026614d410488868267193c06c87bd03ea15e437d94d52bee511477340ed8a2210bc0d98b5501b20f146828d070f7a07d451f8a431a12272c0aa8159134632d468189f50bde3d040bb86fb29aa23ec180803300ae02dc057c14507e502ae3048099006602041f987f50ff24ab441a8803058230ea009cbfd011a341468387bd00ee2d540fa8a3f148602ac27580ed0046107c122811b036602bc2bc92950df623ec05c80b701ae036c997887d0fd2004c49388bd030a062468181730a96342ca71813305725414668874b055d06260fa87bd0af223ec472851928121e2439b95f70bd618d20c2c3eb2bd2192cafb4173897204cc95c950f057215c468540af86923412055c08d0112341c03b8d0516aa0584175816102c6341468387bd00ee2d540fa8a3f148606cc055811b07060ee45c78d99030a340c4fa8cd1058e3d0494a86fb125a1ce405c80b701ae05cc0d740ab815602346838d05004602a40578b8f076e03ba057c1b300ee2d540c581891a0627d466886fb125a1ce406d8c57115233fcae487810946562c61e40ab9a0e34145aa844f067a0ee401180af01562e3a1dcc1b302c2058c6828d070f7a01dc1c18b8f1b320614681856b19a10e0e6828b5501aa076c37d83498a6a221ca1689f4867b0584046808900ee0bae20b80d50df614d40d840ed9eb213ac5fe8d0700ee2d5468281f501de112407681d103f20bac3c0848518ae18345b68cb485d706cc3de8b55089e117c68189f50a3224b4397873918ae342ca3f8cd081db))) (q (ReplayFast.packedGroup 6 0x11c0068e211d3a0564006c00d056201ac000900104620e9c03b8095259e520c01282c70cf619ac05984ef227221ac8a0406b891200045cb87e3055603d201ad65519d100060b5834b00d602d433d866b056201fc171837506ce025c00080451cfe3cd401a804b206e4a940e082810632164c2d885970556024cafc89bd05c20dec0388c2119020274246855913da3f540ae915d200e04dc93d40718cd6040c285860918764ab442b892910725e54083807107c90276610833f0146036c2168bfc806b05ac0008045012e0ac401a80c505be029c76d806b05ea0a0404e8495091a4cda062c035018a05ac0008045012e01fc1b382b11cfe01ac14082ab0486031c43f809d17f201f419440c780d64cdc246847913da06fc6598c0a818b01ac0b582b100fe0d9c04b8001008a39fc062954102d601fc33d93e10002011404b82e3056219ac2d186ff107a4c0406340c58cf6040c640848f201100d633d816b00fe4f840008045012e0b8c158806b006a051c6408bf9018a0dec37f8839107a4ab49808183030e40149ae82811f91061e3358a271fde10f48014147806a05ac03f82630cf64f8400080451cfe025c1b3837505c60ac4035866b0206051c37f8839107a4ab49808251030e0bd41bd8183144e14047da41878be633641bd8183144e38a45f58fb483070a0429241479f3e3e6c3038a910be64e82081c67b0a023eea01ac16b056201fc04b8001008a00d4171867b27c21bfc41e9301020601ac12e8c810882110c93541038cd6031e00981b3075e18ca01ac16b0002011473f809700fe0d9c158867b0a02031401a8fba818b05ac0008045012e0ac403585a3190100d683197630502004c0d99755075e0e8454b4001800212440b5807f00d60c9c9b08034800312440b5807f06ce01ac00081b1064e4d8473f8f3513da012c29f84b705020f344de8712800300040628ce8806b0d9c263894b06323cd42ac80c705021a8c4de4001885e025c0b5807f06ce0dd4171867b0cd630841c08001006a3e9c7ce8f750b66579c48e881b064e3e8c38782151f52131c7d24035870210bc08180410069040e2dc867b0cd63e0c7c695e728b6285201ac5b90cd6366c10f883b0fbe579c2fc8fb30b9e051a000c38102d601fc217836705c619ac01a80370b7203c410f8d9b108220ec40d87fb0fbe02042fc804f0b9e0924000908c806b0e040b5807f06ea3084217867b0cd6040c131803520ee420483e85d10b661c3c2fc83e5122a1314958876120f5040e1c0842f02d601fc1b382e30cf619ac081907722a216cc77c90f9028e173c2fc891d10361fec0abc0010101051e798824926a639fa081c67b0cd657143fa87fd2562247caa795e727c207942d984c522b6134c8af409780fe0b8c002866b012e10bc33d84ab016600d40818ef907020444062c67d018904468c480f121e903160b5807f00d60aac1b380c51cfe090a081c09701ba0c9a04bc16b00fe0d9c0228e7f012e1404baf4097812e05ac1a582b11816001422192ae812f05ac03f800506ce12442a4848d012e39fc21382ab04865d7c605843b08864902069c183011f0974002407f801a05ac158806b132a091c03f808f005260042ac40c78a7e5b9a047c16b0562265403f800526c2505c1bc8a7f048e023c1a5806b0cea19f408880d30ab2055c02f94a7118209744c480c681a705ac19396e1040101fe0b582b1048e26549b0808f00d6133c29f814700be02cc002825d2b2201fc5c4838b24b101fe059867b0cd6040c03f898901a6475a0a3c53f09e200a4a0089ed19d20a0473d8394811f05ac158806b001a4a7ca3c8995028e0c9c2e58e7f011e0aac99382ce828f00340b582b1048e2654035816b0402546478b96e12caa13c45e083d9096905060c6960880e70afc039413d888610dc7fe4137806e0b9208bc20507122ca2089c49726f209c4515400f93120c0c0be82e3001e132c266844b02c2388467280630226369c3f1411380920a1c1c685972549003e4c4830302260cdc0be82e3263204c409b813d294e003c0a39699022e050464181870a9a28aa0c3c17d0fa21bda09bd3191eee1d2c10c80c8801f262409882e326321a941818113066605f409e81470b9a003c5158271058a0a1c0238a72801f0c0c1718989027a051c089931906de125c097800f09d1045e01180a9172e0a1a089c30305c606dc1bc811702265cd208bc30305c60de40db82dd0376044e01d84ca81934d0451540c1833a206c4028a39026d02664469029030e411a04ac16b012a400433d866b008e045c00183f704620e9c89891291c2a459a04ac00307ee02542b493e102d61444077842f08de01bc02183ff113a4acc04c87e304620e9c3ed8093226244a48d78456813305ac04a85110192107a04ac16b012a3a8421780030a9208c41d387db00de44c4894910900861c4414488511455025671085490fc5000e087816b224a000c0c88231209201bc0ce91f28007043c0b580032092449401ed0010461000e087816b0132483489285b9007a0624905818b23e61d7c00181af142e4812001c10f013248343af9125007a16e4aa38003108220fc41e880511124c040608a9d012a19bcbbd8113077506be89285b90e460a64ad8837b03c601ba0c5c0b501320a1a0c4c099241a062c45e88b100de449405a8189085e) (q (ReplayFast.packedGroup 6 0x2de43ab83dd01320e242468897101e05040a3810329ce17cc60c40c581ea00c41588013069601140d9807f0b5e12340628d28820700c41588013008a06cc5bc834b001a126c08183dd112e203c0a381590be6305a0acc0310562004c02281b316f20d2c1ee8897101e003424d8389063e2f6442582ab0725051e610831f1aa1040e1c487850f7605ec6968d511ab6329c271884b198903d6158801301ea1f043dd875712ce35a207ac10312ce00c415880130696040c2a481b316f20f7444b880f0922123405983af01ea55020a0cd53063e308a081c2ab00620ac4009834b0002040c02281f9277a05040d38ce107a6223c997813d06ce328c1cf80b2828350cc29a81e682070aac01882b100260d2c05e83dd111e4cbc08183672e8a04f60d38c1d1ad23194660978b0be635342448d28826f00c4158801306965d12081c0b3036600c4158801306960b1c4ad83ab207e0b0a07acc23020a0c7c6a940d783b2256a056c12f093500c6018816a80e735340d38d69183a036c1af807080af06cca2080ad18460d7c6b84031a002059415880bd001a01d433e8013036600c43938725077a4da437a86a9011a022403983d713da031ca1c82c712b6128402b40c79ad61b5c6af40ad818e06ca018d00103660ac400982ab001a12240b28077015a00c424c80c792d625e41ed84af1aa500c605682b100260aac006844920020594a4192cf1b7e16ec16582c709160d7c0188d68815b0ac400982ab001a1224224900102ca01dc063853505860b1c06b9483259e36fc056835f0915035e158900100ee0594006844909120aac063853505860b1c3a7842f0cf619ac00185b707f22284980863323fd031e00980c712d61262063c01329064b3c6df8345058e122ca1c80c680e71c941de936900e61562056c0ad1ac5031e1af8d6880eb01d4063848901ad01d603a837500ea0dbc07a82ab000219ec14396091b0e4efa07ac07503b2031c32d848d0912011401d827b1b7a4ad203ac0c7056212341a584890cf6011407a8a9900ea40d46948013064225aa03ac0c70912011423c82b100ea12341a5800d018a116c0aa84f32b521e6c26284c1273a31cc09e40f5818e12240b68479091a36fc22d80c7056212341a580c580265d1460e81a700fa031203ac0c7091211e423e800d000219ec155867d1e2e05b4183804d050e4efc4bd8c7905a2456475c807481d313bc89d93c30165035e006816a818f000431b88e6815b19ec3e28c2c80c3081c4b5815e80635cc455c9438801b01841a6816502b2003422d80ad18a20dfc00992cf018e5cfc01840c7804a0b1a056c00d02b206cc030834d02ca01bc05682b1002502b622d807f013335a469485f3183901fe375973e801b00340ac81b300c205941a680770002055403f800300de05a404c8203018a067c4b5801280ff0034030834d1b7e3142018cd6906be3072006c06102ca126c1a68159001a012433d807f006202b402d845b0b9a0fa2056c03100fe056400680611eb2059424d834d009200547108091099a3a4405682d71f560e1c10c40ad9eb213ac69082030a4500c603f8159001a01847ac84eb069a0594024803100ee18042ce8e891a42080c05694831e4e13a2056c67b0cd6000c0378813226259d4916407f82b200340308f5909d606cc0b2834d006201dc000867b0cd601fc300859d1d1234841018013015a000c03780c512d6204c0cf9052815b01847ac84eb00fe16747448d21040605541a680010cf6520ca7d8a55045901fe030834d02ca126c03f85930bbe198c1a3845b18a2016a03fce8902b201847ac84eb1a42080c1a6816500ee0d7413590350db64b3c001843d00b50186710807f1afe02447108159001a0124030849b00fe02b41588013069601dc062896b2e8a14d422d84c9099e36fc54d8c72815b1f2c0748b8f1afe0f8c522871b291101fe030849b056205640068049002a024403f80ad0f960dbc1ba846d0ee61364365903512b6111c1548bd8815b01fc158801300c20d2c03b80c5015a25aa062c013034e01c406c89fe815b14d4158801302b2018424d816106960034024974508b6132430d84e718e6077c267407f8562004c0ac81b300c2126c32d834b00ee121406a81db01d201c44b5898528821d94a2b81c280e335a44d881a680c30aac24682b100ee01c403b834b056201fc0ac80610365027606b810080c30564006848d04ce2e3c33a87d100920054000867b050e02b43cd8de11ba2111c2b1819d00c101fe0098211179a03644d884d5184201ae0ec8c22801b0ac4062834d25d601fc24d806b0cb60acc006809d12f6582406392cf0cfa0244a4c816d153e5fea063d2eb001a01fc24d82b300d602744bd80c5069a19ec9f080671c42091403b800105c60d04a418003293201bc04c82532ef2114450540c580fe126c975806300d62e3c04e814112f5027600088e680ff0aac2468001001a0ac4159807f0a86158c0308097833a06ca03fc07700e305b424f400d85564bac038807f09360034035407fa06e4bac03180010cf61f440b29391040a19145c7803b031e549c1834071a06e4bac03180010cf60034035849b0fa205941589391040a259c322834b171e00ec0c78aa300e20acc66d80770a860c6422c83391c8a3222038c4a5049d01ae32d82f0801b146c17e40018002) (ReplayFast.packedGroup 6 0x144403fc44d26de393203cc0010502009c2ab8e7f0e423cd4765853500e2259c2b481d9016a2ddc74a898900ea1f240d68325078e3eaa03ac001017a32242e1896b112e2e045b39321045d01ce0008e9d014239fc3908f350ad201cc07082d91e1a2ddc22a83f480e7000436c837106ce2ddc1fa8f1b05c1009e000807312ce15a43bf86c30daa5be45a08071050207640138a2b06f2054c03a829f047a08ec02284171d9501d6000941707e9009e03989670ad21dfc36186d528d62d0403882a70f9237745e383df25c600742038a932892178403a802705d101d6000801d00ea029c1e38a5680eb1554017407382d601c6038801d021a5c1a038c00100ae0a044b381d9145601c42ab83a71cfe3cd408682310bee1c84a75807509860994070807302b501d618183cb194d01ce7ff835c80e300045158569168201c43708a7307ea3a740e9946e80e300042b4877f0daa5be4033872103623cd4765810d01c2100c3b980ee80af00044b38510808b09343139350806b2e1465340338b7a4c14200403188fa1192010cfbb0eb6003608c8106800301cc0388057000200341c4848d0062011401a802106ce0dd4158834b002606cc01980d327420ebc27d8d5c80e7259c02bc03100020114006803500420d9c158807509361dccbaf805702760b1a02bc031004200040228375056201c400981b3274255041d784fd1ad5000601a803100420d9c1ba82b10696000433d84890922004c02b80731c76037405e81b3058e0ebc09d8d711aa6331c08295a305560a1c06d888f18d60984997822b052101ce000803500ae00c40108367089a2fac27082b1002612441a58e3b2ebe06cc16383af034604ec3a64057889601dc01882b100261244244802106ea0d2c000807312d614d40f3840f00ad018603080791852140c60140798f7225aca6a80db17fd00d603c8491006200841ba8c21056201c41a580350216112c22295a92df612c4b204079806200841ba8c2100e2003460584fb09fa30741c48c18807f06d426383188043008401f8031056202643658079048e1314525807f056200fc0108099098e2cac16182c6813300fc03c82b11296008401f9361098a1aa403a84c70d5614b44f68031069602f400981b312d6031a01fc099004200c41588071000219ec33580ad00ee00340b18161011a022424484910a560aac062828701520d840118b8f1b3204ac07b884509920b1ca098559007e27143a78ec6818b02b40068001033502b6155802100620ac403a8001015a4d4c4ca81f90c3e0f9a056c0010132031427080310562004c1a581b3015a1244baf81a3075625ac65140ad8562026406280ad152a5d7a062c099015a00c4158801300e20d2c03a82290d2605fcb0b84f326a611340e18a9518b63acc32a8d23091a1dcc1b7845a815b01c4217800d08e601c4217800d1d865954254409980620ac4038801317b200d40068045181606cc1d596e4806b084401882b100260d2c2448491182e30749e884af112e01dc462844d0556102ca158bcc8043026401882b100e20004010856d0fa212342489391022e081433a927f282e091c01d8f1707221c1c64a84dd076900860008021093638ec010849b013200c401a812f00620ac406b81b30696076406e8c1d126a5daa01ac1b30042126c01882b1002602640388a99006a3fdc4b183ab00ff03742454035806202b4010c675013200c4158807100ea1224022941726c21214010807f1532116c52584c10e0619d401a8c730b225954996403580620d2c01a976a80ff00c4022867d05620d2c03a867b00764f1c34087770a620312010c0750cea0264a0b848500621224022867d05620d2c03f836f01ae1c7c23686f300420b7426785351f8e3da4151407f8062122433a82b100e20c1c03f96e4818b27b41644099801a112c006812f006101fe018807f153203ac06b407f891a01c401880eb06de256c163915508b501e6225800c80e300c41a582b1002601c41b7837500f212342488549040a5e5c00681b301ae512401d811716f20f5478b8893181632f464a8d2510e60aac0158c5a80f300c40388375056201e409b8c1d00fe00340228d2901ae01f4002407f80e204dc03c81d900620ac4009837519460dbc66084891a9a30740f9834b1ad654ac447932f2f1627fa03cc0310562004c1a5807880e300c41588013069601fc248807100f35d140d3407180620d2c158801300fe122424880fd01ea0efc00081f32b46225c447932f026e30745358a6f1a9a026406280db02aa01c421680772dd201e49a981b3032602dc15581cd18ca047487787e481fb5d146b440c580620ac400981f300fe12441a587bb2b46225c481809929fe355a04cc0310562004c0f9834b2b46225c48187bb00fe124424480f50cf6253c354809909661f1409b84970656223c43e889703e60efc6a68d5f19c203f406d8729039a328c0a583671981026601882b1002607cc1a595a300fe0004a7380991c7606ca04cc88f265e01fc24880310562004c1a5857719460d9c155813c80ff03d401882b100260d2c335800d008a06cc5bc807f018a1d5c1ee8897111e203c9978099091a0e240818c0b038634b46918d2f1a4a0aac4a78c5b0d5e23e476a90ef2151040e08182110be605ea081c00d01ea00c41a582b1002601140d9807f018a)))) (q (q (ReplayFast.packedGroup 6 0xb2097c2710189048e581807481970c5405540c99e8a0312055ca55018901f61f0863e80f71b4c016407586260544016407386060c6c0164065a99623f449588fb10fa14f439883a9104a54149b3802d05722572015ce750a6a0dac088896706960194243802b1842308c038c36b005a2fa40bc836b005a04dc5f486e707861ac41d882a717e62f3403880cb183622040c240718f6e1d9c497952c805700b473a8535005617bc73a8535005601dc05f80710dce0a9c03c822b0caa3cf40a189a0805704444b3802b076235c2015c11100ea01ec0f681111aa2331453b80db054e31a4414931d02e604d442d885f10e64c8401580b70b910196088806500db04f460585ef1a59019603e8111019100b60398bd9005a0194644811114d10196039806d194e1efc055802d02460814bc38065090e31d464e8bd906a63fb4a388a3080db04bc039814b0f7601b405583bf079e048c0168967193e256c0d9848714f64ff464e8ca1111e1934397853b097a1c2412c414b805a259c654412f805a259c654806d025e06ca07bc0f726c104be01680ab00e61b943dd83bf02460ebca088897111e27e44fe88c5090e327406d864d1432390412c862d0c5602dc396872f295102ae5ec80730be23252036c549005b048c03680c500e6251465385ed22ea007409780ab005904be2f78b32815702ac65181f500e614d49e9944517b100b6016839704061f24036801d2e0e0dac549834b00e6328c0fa8945194e17b42b482bd0efe2d0439e86a90daa3dcc1b4814a805b2514653802d025d02ae0368945194e01cc2f78bc8805b01b4039802d07e22f22016c01d005a0364039864f166617c40ad8b5f10be256498e85ef04aa2d64653836d030100b665181f500e6193c29e94cb1cfa24b4afb88fb288a16cc997887d137226d49a689590ba601540558203085e1d24221843b08821f3c1bb8065135600b492e415b80e6328c48193d30a6a19ccb1e873f057901b60ad81d9030605fc03641838ce601b20bfc585135d01b60398ca327a6241c44c817f054e32249cc8a1f069601b44be900109e101b66518073054e32249cc93d3120e2264036817f143e0d2c0c1936929a6073ca274183991228041c2417f994601cc9e98907113215a400a82a719124e6450f81d912fa07242a683a480db0a9c0c48ca302fe31dc644896b03b201b20bfc189194601cc9e98bd1120e2264651817f194e36340c1417f994605fc5ac9441030505fe061801d02fe31c20c4cca300e64f4c4838899054e32249cc896b12660d5465381d9031251041d180c31665062665381d917c1052e0398ca3048228145018c49029632aa0c3c41b2b51060e1538c88830302540b5417f873a3222088c37710a1037611a80551c1502ee06e805f000a02ec088417b8732223a0bbc1e10669057641b87e2812b05b4750809505f205740b6409580ee000c217816d0b8a53dc44f87df02ee02544509301114e210c03793c100b6251c319863102f6162430186050bea1c2c38a8ec502ca09640cf96c482ef01dc0bb85ef089202540b68077000610bca7b88a7108601bc9e088a311be016c0bd91f526e647e40b6842f00ee000c03794f7114e210c4a393c1240205b4217807700065da4a7b88a7108601bc9e084c3086205920bdc06f02da10bc03b800329ee229c42193c1208d05de03b800315c205b603780770006010c2178ea1226216f41ff88a7103a201c04a9029145a448a0b2c043085e16f44c7415d885e01dcbb48002806b1c1c0ec8029128a00d2097c12f17c1056e6538bd90bde01ca0a2c3fd114e1ff40cc81952676088c040409d828a02720acc2890189055609e8c1506fe0ddc2f78d46826704cc14b414b8f7a3d044808931252223ec43e932f120e05dc29c81f501b20bdc14b934d2c7624b4a22952d00a6174c2d980aa819f07542f7813e80d701ac3d680cf02aa2ce2067c14b2882033a0a5c14b180605560a587ad0cc230720a5d7970a6a121c3e687ad0a8a305c41881370c9a2f540678c1b077e04dc3d8821128ca4fec25e858b111d03263a48136800300040644147800206a20a0c00108d1020e0008082827b000469540658002019209dc001095904de0008c1e825f000431c411f800211aa08ec00105590466000811e822f000459b411380020602085c00107e9041e0008c36810f0004043410580022702081c001079103f600083c681eb00041b140ef8002170a06bc0012a49034e00093ae81a300049c540c780022da2062c001145502fe0008cc2815b000435b407f800203ba03cc00118cd01d60008d6c80e7000465240718002353a022c00103b9009e19982da8033000428840158002009c0258047003200544b3856903b201c436a86c302d606ac0398a570ed61dc402b936f01de09d403f8ebb06ba011422a811e80e7009c0388967008e012c068941702d615a439f854b2dbe0af4000843507e901c64b3802701a2012c0238019016a05ac9b084cd00e20dc41b38319022655c2038d3610ad201c49ad811280e313342b4877f0a9614d45bb81d92dfe26240b5834b282e01d43e483df035a02fa013c07102d6009c2ab828112ce01cc03c80998db20c6203cc001004e155c74e8967050201cc1a58e7f00e2076403c86c3098e1dac3b881ab013228ac1bc826512ca119a04cc00125c6) (q (ReplayFast.packedGroup 6 0xc1468bc50882001202dc03100ab0dc40624049946e461a018c16b0007000c225805b005a012401880030102015457080fe80ab1aa434d80af00aa0a9c09b8c210f6e0154044808d02c2058c1a5802d00ee004c1bc8e7b08ea151c19b95c900460c8c21f82d528ce035405a80f903fa085c0f4839f0dca0fbc326935502be223c4b38343024102be1b780450226049c26c8f35087d02060188003085e02ba024c0030302016c01680310092000c018806b80e201aa024c05506b60a9c00940038006012402d802d049e40dc146403d8516043a001c05b005a00c403b8003016a0a2c01e80b702e607540408137169e004a05bc31505020114ae480ac815f5d2c05b40038062000c05740b780b6395c016400380060244295805b025200b4018836f008a0ddc05b84d90d964f84034855b20be210445282a90166226c35f40b78006016c016803101ca39bcba583b48007000c02d802d0e4a4fa400c82050f9a25245a6869705ba0542001c05b006201dc0b9974b00060d440a995e480b7016c0188375016e0154044808d06e2004c61087bb06ce0d2c03b8449018203cc3c08b8f057e555c18440c198c2084205bc05b06ea00c4057405b80b6214405b818100620814a98806b2905016e05b844b016e00c402a82e3085e0604750900d04621124308883925620b8c03f846f16ea295402d8717233502de00c803100ba02be0b98c0a80bb081418d87cd2f0e1b442758b4d27d2048c2ff827880b70aec75640318062031405b80af00ba259c2a4805b0252156c06c405b85c601dc05b80c1000655ec42088a505f6016a02ec05d0031036652a911a818300c402e801306b200b4418809c80bb017405bc085015e0a1c05b837502e60b8c01880c5015e0404295808505324f84bb494df0f5603643d480c1108102de01880c502c602bc05b80f7011a022409983791cf60cdc09f829b01520c8a09fc0af087e03da09dc54900fd04ce062836f087e049e14d85a1171d03de0168031001e00c405b8091018a02bc042854d01c10396048836f19ae039205bc02d0062031404280af14aa094405b830501ed02de05982ed02fd02c607b80b2806301dc01880b106d60ddc0b980b7027902c6018809102660b8c128825b00de0c2c179815301620d5c8c240b182660b8c0a98031012202c4b1b938881630a9c2d540318062017612d8180806302bc08081270266080c1b5837707c204ec15382870152008c136825102c210bc10d821d07fe2274959805d060a0bb484a898302fe02c4232846f2bfe00c4847405d8266086c217810104060dac1bb83e1027609b410e83ff114e02bc09382a7050e02a4011811b027e098403c83c504a205841a58089011a0b8c7c287e71a2202cc0b282f3032e064c8b980b1168e558406a846509060e3c1488187064a216c42f869f0dbe21cc0e68e831f7a0cb402e814c827f0a345278f850fce375c059413b8112023417185271bc254bc9c492fb053e164c2cf8b8f00361b7415f81d71be904ce016837100c9040608082a700920404101844b056e0244710894502e6093c3a180af050e0074099837f027a25141b885ef056904ce3a187c90baa131c5424101849e1d0c05780c5050e09c4080814702e6041e225801912ce152417a4101818a1d0c0578287053a09c400983f700ee000c1ac802d089600640488313013a5e1c3e6893c81ff03fc18286be81ff136c05940d9849e2712057c25b015e0604023808902c2036207bc2f322e50366118801d0a92105c06280f300fd02e61ea9355027502be03b8063128a05cc09e80af06d602de2f7813f197e0074153810500f207b45b640af86fe018e06283151be2018c0858667015902760b9904a810300741184071854e007a032c45502d10156062801f803a06cc00f807108aa307403c89451842084400e809d026e193c21780d9184614f4a6580652bee39f449688fb0c5602e402a8081265e1fd4b458294813b07c409b864f085e03dc06c895910b6217c4398903101e5ddca65963b02021c5c38589e513c22fb405b80b90662027405740f7826e1ef432783c50242127410686e7030623ec997834304b20a4c0fe872f04c221fc07f4071803e30749ea970706d60d2c00f8945020e308403c81370c9e00741e28071041608340f8814b0266071c1cb80ff0dce04dc9a488ff11f621cc12c832f0e720ae40fe80f72705052e29a8539029504ce4a28c21041a1b9c08387c9026e15a44cb88fb02660e5c07f4183a69204da099c1370c9e0f149978259052a1cac39c82610ef207fc0fe4071ae0e0dac1a58945184201e406c8133139201c2099c137041e084c4dd82972e3a5d22038c203003a1f24b83836b15260d2c4a28c2100f204dc327801f0ad210bc09985351cfa01c4afb4133826e1d3c40881f5128a30843e482bd0efe1cf439d86a90daa0d741528f7306e6102c20e942b184901c606c93d3125a23ec2d985e3265e21f4099934c803f1f549c884870a6a15240d9811112ce183c6108c2300e2214200bc017003e09dc390417f84a242120b4c20326462d341bf8023250e048a0a9c153040605a203cc0c5128a2f3463485ef00f1033e1538db480430084baf402b827a0014082802b019d05e6221800482e710bc069415b8c1e00b2091c12300e5052e0e582bc8287572403f41359062) (ReplayFast.packedGroup 6 0xdc8318fb707fd00de04584c32bc6339a018c0032ec6098c2d183ff113a05bc3a3895e802300b40048010804f000c27780b3276e4452008c0c5050e0d9c1ba894b282e39fc069844d2796001cae4838900fd002e00583710059002e0168009018a17340568318801300b4004828900a9002603c82a7050e012c1b3837512963b2c07a807f000601e4153894b00be259c23d80d0800f2faca5c4003800e05f40014007805a092c001c031001600b41ba8027001600240b980370006252c01e800b005a39fc2128027001600b401e8009011e004436c81730502001c001836726c24f2c66f403d804e002c016800906ea00b4143808302e600debb48080804f002c016800906ea009c14080370006142c0018fbb0b7e00b40038319009e131c02095e301c500de0138281006e000c4a540378096023c01680071cfe16b418c81c1014214fc73f85cb0db2131c363857d020639d406b4027850e00b40418027000e00fa013c00309c2023c04b804e8017014c004c34b0006002c13193e1001200b4112836706ea0dc441c884102e6004c06292b3114a302c4a5844d17d6009c1408048804f001c001936112d23084026828704e60ba40f582052b4601fc449888f006e21cc01e4009800e03fc0048a2f2509002e003800326c2002c0168371018a252c01385cb12d2014436c80cd17f2001405980f12b224742028c02d00060dc44a580c506ea05cc52a805112ce2fe4605844501750146016837106ea000c00c8445098e02ecb7c80d6804f002c008c0510059002e02d800b054e007c013400b80b6172c171800326c2001c00980c5001603340048011129625a47a483d123a1002e00580c480b7001cb18405384ba0022028c007063101269f08007002a5a3c024874517f100f651b83bf184256dc7e1805100a607cca78830117c605d459a400b94aa002a01bc00308de11e4a7b8ff301da3db2013c4df0031004617680de801700b400392850012110c0a4800700160c14147400b800e02c2004c0070006001418282ed1ef5001e0138007005a00f400583df00060024013804b000e0dac9b0941705d238b405281fa8017009c003802d007a009c00380090016031434d85cb058a0a04008800326720cccb0d894b134214fc08f401180062872005c009050a02d4003802d002616e4001828d094e0014047925b02f256dc7e18643026d002600380090016069400180070012002c1ef817702cd002e03985b90012001c0168003051a0014059830b128a05cc51b8f49232a4ce49234009800e00b4013800300221a6c2e58129018a0a1c52a81190a8e0a6c13881d101c2558408d831d258235e426381b5015e0e941b78173000a002c0948003133e2f6c0de80088017000c93f965d1082201440d85b9005a1c14adb800b006e0c1409c9191033e40ea01bc0b32026593c8494011800e00c404280c514aa00b4001828d0166129c002830b02f205248ca40098006104c4268839253653348d191a107da4102003c0e5004e030c142804b05c6000c062801305120a0401883110b720d9c4a59361282e14fc07a80c1011e004403f8205071238b4174865914e2024c2cf85cf0d9a09f41bd9287272216a401b80b707ca299c3ad805b268e089c7bc8f8700121a14003405b87ca16e441c883f255a24e402d9761213902de2dc8041044e20e4956805b04ba02da01bc5b9000604240208227107220fc9568939006d0306061828100620d9c0138003129614fc07a8375282e4d8414283110b720d2c00983bf018a012c05a82e3026e308411087bf107220fc9568939018201fc4b38205071238b4174865914e2024c2cf86cd04fa26f41bd928727221cac2d481b3014600dc7fc864d02f5030617180c3050a00c418885b9044221043fd881b06ea05cc001941726c2252c140810b0f3a2ddc1cd80c100820352008c003001a013c7dd850b0082251c304883910824ab440d94bd04d2004476740c3818603961b8803081870b8c00180c50062021418880ab050e16e493f829b04e2089c420883f10361fec49c837506ce252c0b980c312ce08140608e650cfe035400680210d7103565fc81570009030e0628031010a0a1c138836700060c444a5837524fe0b8c01385b9044e210440d829d053602ac061877f0a96582408140c386220b8c08e8423023650ec060c0b3009e2fe205bc0031f963de47138fc480b7000c61d935d21c249dc13f9004806f00dc8e391c3238a427c6c991b6806f30ec9ae9274804f0304016803100b6000c1538013006e02dc99c80271cf6030c0ec808f07560eb42268f17174d023e001808e816f030401b802d015f000cbaf8305009f000c05b403780b60a9c0608031010a4f84001894b015e0de438381d909e20014b7080372b6e28a402785cf04920122057c0c1006202149f0831d06660dbc0b9802d0006098c82f883925365d2c05780488183016c01880850622173400180ad86ce505c9b082a72e6a13340dd9571058a4d0427680c9097e177c11f95f0810309740018fb080b700c4062811500b600b4042800327c202040248305015a5d2c05bc25d0fd902b6001908b146e3e02024c003000a5d7cba580488103016c0168031018a045404083df000610bc0b9923d12a202b424094808103000c040828d1cae5d7cba540af860a422ca668f808103))) (q (ReplayFast.packedGroup 6 0x25ac80081a10209001e000800512ce056c2a48013001e05cc8258d2f00060ebc0824001810a0002002c007000a01940b540059d420012003c0071d4200040b58095001604d2003cea1000d003e02e802c801b0b8c2864009a9a601e2001c0032245001e003800d001200b40009001018a0044a758009005a004c007802516de0ebc5808c3e8023000c03a8289085e13bc059913d0022010c38b81311842008c06c8273014e00ca007c01314922fe2006c003000205b40b5400b80260d64035400986b6004a003c16b0003000c00082e3000a001c048800902e6051c1b78377008a383c0758c83001e076466b855b055100260028069000a015c0018005000e00241b5837700020554153952f020a0ec483090f48013003400180070026001400082e30696326c0048707028e4f8406584ef227a43d40598043038a137403187e704a625aa004c003000a00041718c9b000e0314144813d06f20c7406584ef227a43d405980090086226c2e9856d09ba22742f78232800f002c003837702e5003600280568017001c00e800b000e0014000896702aa044409e82e300560ad41d885ef1675001e00280070a920062005c005003100260098d2f010e510408240078006001c13180050b46002400581d92069002e00280d28013000c002800105c615b44b38c9b227a13bc26e8707048d001e001800105c6017c9b09417000e05cc092804506de199401a8beb0191001e001805f000a0004a9e8529025e4de2002c007003a001c1ef800502c205740018009000e0ddc1b5800d00f2007c0d9800b08e1003615380068013001c002836b054e54ba003c005018a058c0b080fb011a001c20b80f30275001e003800502c2058c0ae8003000a05840b180c508ea008c000800f0512004c143811905360a741388b8f1c5a04ac6cc8171250a002429593710372227494d88c9001a0764725400d80064a1400983bf05c60d2c1bc802f063a445481580b321ea450489d80b902ca08e4aa484d7112e07bc02c81cc8013093c0a3802e800f00140b08163018a023407d80ab053e105c0ae4005800a221471d8005800a0f841ef800700020b8ca0b836b035a0034a40800900e100360b3814f01f64d84a0b800105c6262400d8afb03f64dbc13b840505d10016003842f00020b8c00680c50512505c9b08005002a00d2006c0c50512004c003842f00020b8c1a58379048e505c9b080bd01de225c4818005002a0e7c1d5932d018e5b6c5c0826f0abe2dfa004c0032ebe3e541778008800b000cbaf84ef000a00e40064015818a09c41cd879d0191001e00a8001000e0b8c0108989098e005a003c0150002001c0138989098e25fa003c0030156031414c828902820054217800105c639ec1bc824713124d8419d8007072a075c226826326e200a4a3c8fc10065009e99c803b0899008608a829f054201f200ac0150042050401880268067000c8a0910b0e2244e2018d79706de2fac003844c804f0504010828100020b8c73d800305c6004c1df80b5085e091c9429361072a001c9f0826326e200bc002913f0166009c0a28a40805f0e7c1d58116804f000c8a0913f2216182435980330bde5322010c0150155005e22682a72c2d00561ef936106d6033a004cf7504ae41aa000c02d00120dc40008375184205cc0628013026e0d9c03b834b002a032c0348be703aa07cc50f8893112e21cc407933f181a19a46698bf1013e008200ac02d00120dc4000816102c60dd40b980c5011a022423a802f0236005c1408bb90042009cae4813b002a035a013c0c5053e105c00a8bf88043000c25584ef274602ca00bc02d00120dc4000816102c6031423a808d011200bc1ba8173050e38ec138829b025638b4008809917f1004600184ab01d100064a58000800f3cd4025853f01f90006004802d06ea05cc6058011050202d4004802d06ea30841b380070696000c14080c50042017c0e08001002e0b1a010d3cb0285000600180b500be14fc5fc80f50002026c03040078006004c09b87bf018a505c1a589670712081407d8007089a017c2438bf9067e00046e180db0145004601680c500120dd40b9927f05120a1c52a8271058e0036001800501ba43d2004c02d06e20022005c22b198a17bc05f4009805a0024005837502e60d2c00980c5001a0044054828105362e3c01380210db204b401180d2804f066c0da85492efe021a010c02d00120dd40b9800d27c2002c062801104e20d9c01080d70622009a010d2db06310046016837506ce0a1cae480470276005401693e100220c4401380d712ae2ee4186401180064f8401683190b9a0b4c06b957101d1003600180c500160dd40b9805f001a09c4083400d818a0a1cae4813b0219002e1b380672a5e0a7c52a8047172e058420b8e9c801300b41b8800b005a0024062827101061b4cbaf894b0db2035a005c003005a002414080831f7649fc010800d0016168cbb180e70b1a4c1a005c02d06e200b400480832ebe0314138800b16560b1a005c0c504e200b4041975f06ea252c06b4009800600b4008836507c20f7c15383cf00160c4400493e10b46009c36c80370322203411b97631f76142c7ca837d0c1200c41d98889124a26942618ce8806f000c005802d050e1b64008831100124f842d1802704c639fc21297631f76142c7ca837d0062) (q (ReplayFast.packedGroup 1 0x2c4a28159012200049b484eb00120032005c173000a01b2003c00102d5000e000807300f60004002837f000a05cc0008007002602740378003010e) (ReplayFast.packedGroup 0 0x380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38759 : (runProg 6 (evenMask 217) (s38759,get4 s38759 0) p38759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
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
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h38 h52 h74 h76 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,Z6855,(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4392,(R Z7642 u94 94),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5262 u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2700,(R (R Z6128 u74 74) u94 94),Z2700,Z2700⟩⟩,⟨⟨(R Z165 u12 12),Z3593,(R (R Z7051 u74 74) u82 82),(R Z165 u12 12)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4636,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z2010 104),Z5528,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2914 49),Z6272,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3761,(R Z7184 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1303,Z4853,Z1303,Z1303⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z5719 u38 38) u102 102),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3062 127),(R Z6551 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4016 u38 38) u102 102),Z7339,(R u79 Z647 79)⟩,⟨Z1456,Z5134,Z1456,Z1456⟩,⟨(R Z2503 u108 108),Z5868,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3229 u94 94),(R Z6738 u74 74),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3430,(R (R Z6896 u74 74) u108 108),(R u65 Z25 65)⟩,⟨(R Z886 u22 22),Z4448,Z7677,(R Z886 u22 22)⟩,⟨Z1799,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1799,Z1799⟩,⟨(R u113 Z2743 113),(R Z6162 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R Z7081 u74 74),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),Z4724,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5554 u38 38) u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2955 113),Z6402,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3810,(R Z7226 u82 82),(R u1 Z414 1)⟩,⟨Z1344,Z4890,Z1344,Z1344⟩,⟨Z2328,Z5752,Z2328,Z2328⟩,⟨(R Z3119 u116 116),Z6595,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z690,Z4158,(R Z7372 u108 108),Z690⟩,⟨Z1503,Z5153,Z1503,Z1503⟩,⟨(R u113 Z2532 113),Z5991,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R Z6758 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R Z6927 u108 108),(R u1 Z43 1)⟩,⟨Z963,(R (R Z4518 u38 38) u102 102),(R (R Z7700 u94 94) u108 108),Z963⟩,⟨(R u52 Z1834 52),Z5419,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u86 Z2792 86),(R Z6194 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3683,(R (R Z7118 u74 74) u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1254,(R Z4773 u84 84),Z1254,Z1254⟩,⟨(R u106 Z2167 106),(R (R Z5621 u38 38) u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2995,Z6447,Z2995,Z2995⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3847,(R (R Z7246 u82 82) u94 94),(R (R Z485 u12 12) u42 42)⟩,⟨Z1388,(R Z5067 u84 84),Z1388,Z1388⟩,⟨(R (R Z2370 u38 38) u42 42),Z5783,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),Z6660,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4208 u84 84),Z7451,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5189,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6035 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),Z6783,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z113,Z3543,Z6992,Z113⟩,⟨Z1023,(R (R Z4592 u38 38) u102 102),Z7740,Z1023⟩,⟨Z1913,Z5471,Z1913,Z1913⟩,⟨(R u127 Z2847 127),(R Z6226 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3730,(R Z7150 u74 74),(R u15 Z318 15)⟩,⟨Z1287,Z4821,Z1287,Z1287⟩,⟨Z2212,(R (R Z5676 u38 38) u102 102),Z2212,Z2212⟩,⟨(R u63 Z3019 63),(R Z6500 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z599 76),Z3880,(R (R Z7286 u82 82) u108 108),(R u76 Z599 76)⟩,⟨(R Z1418 u12 12),(R (R Z5106 u38 38) u102 102),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5808 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,Z6710,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z751 79),(R Z4249 u84 84),Z7596,(R u79 Z751 79)⟩,⟨(R u88 Z1650 88),(R Z5234 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2645 u116 116),Z6098,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3321,(R Z6831 u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3392,(R Z6876 u108 108),(R u1 Z7 1)⟩,⟨(R u79 Z794 79),Z4406,(R Z7647 u108 108),(R u79 Z794 79)⟩,⟨(R Z1761 u102 102),(R Z5267 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6135 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3602,(R (R Z7057 u74 74) u94 94),(R u76 Z176 76)⟩,⟨Z1129,Z4676,Z1129,Z1129⟩,⟨(R u104 Z2062 104),(R (R Z5533 u38 38) u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2926 49),Z6290,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3765,(R Z7190 u82 82),(R u104 Z386 104)⟩,⟨Z1307,Z4858,Z1307,Z1307⟩,⟨Z2295,(R (R Z5723 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u52 Z3073 52),Z6562,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u79 Z658 79),Z4042,(R Z7344 u94 94),(R u79 Z658 79)⟩,⟨Z1470,Z5138,Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R Z5882 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),(R (R Z6743 u74 74) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3455,(R Z6905 u82 82),(R u65 Z29 65)⟩,⟨Z917,Z4458,Z7683,Z917⟩,⟨Z1814,(R Z5288 u84 84),Z1814,Z1814⟩,⟨Z2753,(R Z6168 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R Z7098 u74 74),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4751 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2104 u42 42),(R (R Z5558 u38 38) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2965,Z6411,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z3817,(R Z7230 u82 82),(R u65 Z446 65)⟩,⟨Z1357,Z4895,Z1357,Z1357⟩,⟨Z2341,(R (R Z5757 u38 38) u102 102),Z2341,Z2341⟩,⟨(R (R Z3123 u108 108) u116 116),Z6607,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z706,Z4174,Z7422,Z706⟩,⟨Z1510,(R (R Z5157 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z5999,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R Z6763 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z6972,(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z4534,(R Z7706 u94 94),(R Z967 u84 84)⟩,⟨(R u104 Z1851 104),Z5425,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2806,(R Z6199 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),Z3697,(R (R (R Z7123 u74 74) u94 94) u108 108),(R u86 Z281 86)⟩,⟨Z1260,(R Z4778 u84 84),Z1260,Z1260⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5647,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3002,(R Z6451 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z530 15),Z3858,(R (R Z7252 u82 82) u108 108),(R u15 Z530 15)⟩,⟨Z1393,(R Z5071 u84 84),Z1393,Z1393⟩,⟨Z2378,(R (R Z5790 u38 38) u102 102),Z2378,Z2378⟩,⟨(R u127 Z3165 127),Z6672,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4219 u38 38) u84 84) u102 102),(R Z7567 u94 94),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5208 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6059 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3294 127),Z6791,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,(R Z7027 u108 108),(R u65 Z118 65)⟩,⟨(R Z1045 u22 22),(R (R Z4604 u38 38) u102 102),Z7757,(R Z1045 u22 22)⟩,⟨(R Z1920 u102 102),(R (R Z5479 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,(R Z6232 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z3738,(R (R Z7163 u74 74) u108 108),(R u79 Z335 79)⟩,⟨Z1291,Z4832,Z1291,Z1291⟩,⟨Z2230,Z5702,Z2230,Z2230⟩,⟨(R u63 Z3030 63),(R (R Z6516 u94 94) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3884,(R Z7296 u94 94),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1424,Z5112,Z1424,Z1424⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5812 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,Z6715,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),Z4316,Z7622,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u52 Z2656 52),(R (R Z6104 u74 74) u82 82),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3325,(R Z6837 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3399,(R (R Z6884 u74 74) u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4420,Z7654,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1786,(R Z5273 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2718 49),(R Z6146 u74 74),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3615,(R (R Z7063 u74 74) u108 108),(R Z190 u84 84)⟩,⟨(R Z1150 u24 24),Z4694,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2073 104),Z5539,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2932 49),Z6310,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3773,(R (R Z7197 u82 82) u108 108),(R u104 Z394 104)⟩,⟨Z1318,Z4866,Z1318,Z1318⟩,⟨Z2312,Z5740,Z2312,Z2312⟩,⟨(R u52 Z3086 52),Z6568,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z671,Z4134,(R Z7349 u94 94),Z671⟩,⟨Z1492,Z5144,Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z5957 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R Z6748 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R Z6911 u82 82),Z35⟩,⟨Z936,(R (R Z4480 u38 38) u102 102),(R Z7689 u94 94),Z936⟩,⟨Z1820,(R Z5302 u84 84),Z1820,Z1820⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6175 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R (R Z7107 u74 74) u94 94),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4759 u38 38) u102 102),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2110 106),(R (R Z5589 u38 38) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2978,Z6426,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),Z3829,(R Z7236 u82 82),(R u65 Z452 65)⟩,⟨Z1366,Z4901,Z1366,Z1366⟩,⟨Z2345,Z5762,Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6616,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4184,(R Z7429 u108 108),(R (R Z720 u74 74) u94 94)⟩,⟨Z1519,(R (R Z5162 u38 38) u102 102),Z1519,Z1519⟩,⟨Z2541,Z6016,Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z6769,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,Z6978,(R u1 Z89 1)⟩,⟨(R u52 Z974 52),Z4546,(R Z7722 u94 94),(R u52 Z974 52)⟩,⟨Z1885,(R (R Z5445 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u63 Z2821 63),(R Z6210 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3704,(R Z7128 u74 74),(R u86 Z290 86)⟩,⟨Z1267,(R Z4783 u84 84),Z1267,Z1267⟩,⟨Z2189,(R (R Z5654 u38 38) u102 102),Z2189,Z2189⟩,⟨Z3006,(R Z6473 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3866,(R Z7263 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1398,Z5091,Z1398,Z1398⟩,⟨(R u106 Z2386 106),(R (R Z5794 u38 38) u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3182,(R Z6682 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z743 79),(R Z4234 u84 84),(R Z7579 u94 94),(R u79 Z743 79)⟩,⟨Z1619,(R Z5222 u84 84),Z1619,Z1619⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6068,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨(R u127 Z3298 127),Z6809,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R (R Z7041 u74 74) u82 82),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),(R (R Z4608 u38 38) u102 102),(R Z7790 u108 108),(R u86 Z1051 86)⟩,⟨Z1989,Z5509,Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),Z6244,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3745,(R Z7175 u82 82),(R u79 Z344 79)⟩,⟨Z1295,Z4836,Z1295,Z1295⟩,⟨(R Z2238 u108 108),(R (R Z5708 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),Z6535,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,Z3978,Z7320,Z618⟩,⟨(R u76 Z1432 76),Z5117,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2467,(R (R Z5816 u38 38) u102 102),Z2467,Z2467⟩,⟨Z3215,(R Z6726 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z762 15),Z4370,Z7632,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5248 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u52 Z2666 52),(R Z6110 u74 74),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3342,(R Z6843 u108 108),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R (R Z6890 u74 74) u94 94),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4432,(R Z7662 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1791,Z1791⟩,⟨(R u113 Z2732 113),(R (R Z6151 u74 74) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R Z7070 u74 74),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),Z4712,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5548,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2946 113),Z6335,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3795,(R Z7218 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z4874 u38 38) u102 102),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2319,Z5748,Z2319,Z2319⟩,⟨Z3094,(R Z6583 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z684,Z4146,Z7354,Z684⟩,⟨(R Z1496 u94 94),(R (R Z5148 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),(R Z5962 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z6920,(R u1 Z39 1)⟩,⟨Z943,Z4502,(R Z7695 u94 94),Z943⟩,⟨Z1827,(R Z5308 u84 84),Z1827,Z1827⟩,⟨Z2781,(R Z6187 u82 82),Z2781,Z2781⟩⟩,⟨⟨Z258,Z3666,(R (R Z7113 u74 74) u108 108),Z258⟩,⟨Z1235,Z4767,Z1235,Z1235⟩,⟨(R u106 Z2116 106),Z5605,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2990 u42 42),Z6434,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3837,(R (R Z7240 u82 82) u94 94),(R (R Z481 u12 12) u42 42)⟩,⟨Z1375,(R Z5062 u84 84),Z1375,Z1375⟩,⟨Z2352,Z5776,Z2352,Z2352⟩,⟨(R u63 Z3140 63),(R Z6654 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4199 u84 84),(R Z7442 u94 94),(R u15 Z726 15)⟩,⟨(R Z1525 u22 22),Z5181,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6030 u74 74),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨(R u63 Z3270 63),Z6775,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,(R Z6983 u94 94),(R u1 Z100 1)⟩,⟨Z984,Z4568,(R Z7729 u94 94),Z984⟩,⟨(R Z1896 u38 38),Z5463,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z6215 u82 82) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3725,(R Z7136 u74 74),(R u15 Z308 15)⟩,⟨Z1282,Z4811,Z1282,Z1282⟩,⟨Z2197,Z5661,Z2197,Z2197⟩,⟨(R u106 Z3010 106),Z6491,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z551 79),Z3875,(R (R Z7278 u82 82) u108 108),(R u79 Z551 79)⟩,⟨Z1405,Z5102,Z1405,Z1405⟩,⟨(R Z2398 u102 102),(R (R Z5804 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3194,(R Z6688 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z747 79),(R Z4242 u84 84),(R Z7587 u94 94),(R u79 Z747 79)⟩,⟨Z1629,(R (R (R Z5226 u38 38) u84 84) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z6083 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3317,(R Z6824 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z147,Z3582,(R (R Z7045 u74 74) u82 82),Z147⟩,⟨(R u86 Z1058 86),(R (R Z4614 u38 38) u102 102),(R Z7844 u108 108),(R u86 Z1058 86)⟩,⟨(R u104 Z2004 104),Z5521,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2900 88),Z6256,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3756,(R Z7179 u82 82),(R Z374 u24 24)⟩,⟨Z1299,Z4845,Z1299,Z1299⟩,⟨Z2248,Z5714,Z2248,Z2248⟩,⟨(R u127 Z3051 127),Z6546,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4000,Z7331,(R u15 Z630 15)⟩,⟨(R Z1442 u84 84),Z5127,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2478 u40 40),Z5855,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3225 u94 94),(R Z6733 u74 74),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4385 u38 38) u102 102),(R Z7637 u94 94),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5257 u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u52 Z2670 52),(R Z6120 u74 74),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3353,Z6850,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R Z6858 u108 108),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4397,Z7643,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u106 Z1752 106),(R Z5264 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2701 49),(R Z6130 u74 74),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3596,(R (R Z7052 u74 74) u82 82),(R Z166 u12 12)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4638,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z2013 104),Z5529,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2917 49),(R Z6276 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3762,(R Z7186 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,Z4854,Z1304,Z1304⟩,⟨(R (R Z2265 u12 12) u42 42),(R (R Z5720 u38 38) u102 102),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u127 Z3063 127),(R Z6552 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4028,Z7341,(R u79 Z648 79)⟩,⟨Z1464,Z5135,Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z5869,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),(R Z6739 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3451,(R Z6900 u74 74),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),Z4450,(R Z7678 u108 108),(R Z887 u22 22)⟩,⟨Z1808,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z6163 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R Z7095 u74 74),(R u65 Z225 65)⟩,⟨Z1167,Z4726,Z1167,Z1167⟩,⟨Z2083,(R (R Z5555 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6406 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3813,(R (R Z7227 u82 82) u94 94),(R u1 Z415 1)⟩,⟨Z1349,Z4891,Z1349,Z1349⟩,⟨Z2329,(R (R Z5753 u38 38) u102 102),Z2329,Z2329⟩,⟨(R Z3120 u108 108),Z6598,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z691,Z4166,(R Z7390 u108 108),Z691⟩,⟨Z1504,Z5154,Z1504,Z1504⟩,⟨(R u113 Z2533 113),Z5992,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R (R Z6759 u82 82) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R Z6960 u94 94),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z4519 u38 38) u102 102),(R Z7701 u94 94),(R Z964 u84 84)⟩,⟨(R u52 Z1838 52),Z5420,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u86 Z2794 86),(R Z6195 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3684,(R (R Z7119 u74 74) u94 94),(R (R Z273 u22 22) u38 38)⟩,⟨Z1256,(R Z4774 u84 84),Z1256,Z1256⟩,⟨(R u106 Z2168 106),(R (R Z5622 u38 38) u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2997 106),Z6448,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z512,Z3848,(R (R Z7247 u82 82) u94 94),Z512⟩,⟨Z1389,(R Z5068 u84 84),Z1389,Z1389⟩,⟨(R Z2371 u42 42),Z5784,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3162 127),Z6667,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4210 u84 84),(R Z7474 u108 108),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5190,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6040,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z6784,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,Z6995,(R u65 Z115 65)⟩,⟨Z1037,(R (R Z4598 u38 38) u102 102),(R Z7743 u108 108),Z1037⟩,⟨Z1917,(R (R Z5473 u38 38) u102 102),Z1917,Z1917⟩,⟨(R u127 Z2849 127),(R Z6227 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3732,(R Z7151 u74 74),(R u15 Z320 15)⟩,⟨Z1288,Z4822,Z1288,Z1288⟩,⟨Z2214,(R (R Z5677 u38 38) u102 102),Z2214,Z2214⟩,⟨(R u63 Z3023 63),(R Z6503 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z608 76),Z3881,(R Z7289 u82 82),(R u76 Z608 76)⟩,⟨(R Z1420 u12 12),Z5109,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5809 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,Z6711,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z752 79),(R Z4250 u84 84),Z7604,(R u79 Z752 79)⟩,⟨(R Z1655 u94 94),(R Z5235 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u52 Z2652 52),Z6099,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3322,(R Z6833 u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3394,(R Z6877 u108 108),(R u1 Z8 1)⟩,⟨Z811,Z4408,Z7648,Z811⟩,⟨Z1765,(R (R (R Z5268 u38 38) u84 84) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2712 49),(R Z6136 u74 74),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3604,(R Z7058 u74 74),(R u76 Z178 76)⟩,⟨Z1141,Z4680,Z1141,Z1141⟩,⟨(R u104 Z2063 104),Z5534,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2927 49),Z6291,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3767,(R (R Z7191 u82 82) u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1308,(R (R Z4859 u38 38) u102 102),Z1308,Z1308⟩,⟨Z2300,(R (R Z5724 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u52 Z3079 52),Z6563,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u79 Z659 79),Z4044,(R Z7345 u94 94),(R u79 Z659 79)⟩,⟨Z1471,(R (R Z5139 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z5890,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3239 63),(R Z6744 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R (R Z6906 u82 82) u94 94),(R u65 Z30 65)⟩,⟨Z922,Z4462,Z7684,Z922⟩,⟨Z1815,(R Z5291 u84 84),Z1815,Z1815⟩,⟨Z2755,(R Z6170 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R Z7101 u74 74),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4754,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2105 u42 42),Z5572,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2966,Z6412,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R Z7232 u82 82),(R u65 Z447 65)⟩,⟨Z1362,Z4896,Z1362,Z1362⟩,⟨Z2342,(R (R Z5758 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3124,(R Z6610 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z712,Z4176,(R Z7423 u94 94),Z712⟩,⟨Z1512,(R (R Z5159 u38 38) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2537 113),Z6007,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),Z6764,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z6973,(R u65 Z68 65)⟩,⟨Z969,Z4538,(R (R Z7707 u94 94) u108 108),Z969⟩,⟨(R u104 Z1857 104),Z5427,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2808 63),(R Z6200 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z284,Z3699,(R (R Z7124 u74 74) u94 94),Z284⟩,⟨Z1262,(R Z4779 u84 84),Z1262,Z1262⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5648,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u106 Z3003 106),Z6454,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3860,(R Z7255 u82 82),(R u15 Z531 15)⟩,⟨Z1394,(R Z5072 u84 84),Z1394,Z1394⟩,⟨(R u106 Z2380 106),(R (R Z5791 u38 38) u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3166 127),(R Z6674 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4224 u84 84),(R Z7573 u108 108),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5211 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6062,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),Z6792,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,(R (R Z7037 u74 74) u82 82),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),(R (R Z4605 u38 38) u102 102),(R Z7761 u108 108),(R Z1046 u22 22)⟩,⟨(R Z1922 u102 102),(R (R Z5480 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,Z6236,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3739,(R (R Z7166 u74 74) u108 108),(R u79 Z340 79)⟩,⟨Z1292,Z4833,Z1292,Z1292⟩,⟨Z2235,Z5704,Z2235,Z2235⟩,⟨(R u63 Z3031 63),(R Z6519 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z3885,Z7297,(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u76 Z1426 76),Z5114,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5813 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,(R Z6720 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z758,(R (R Z4334 u38 38) u102 102),(R Z7623 u108 108),Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 Z2660 52),(R Z6106 u74 74),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3326,(R Z6838 u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R Z6885 u74 74),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4422,(R Z7655 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1787,(R Z5275 u84 84),Z1787,Z1787⟩,⟨(R u49 Z2719 49),(R Z6147 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3616,(R Z7064 u74 74),Z194⟩,⟨(R Z1151 u24 24),Z4696,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2074 104),Z5541,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2935,Z6311,Z2935,Z2935⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3774,(R Z7215 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z4870 u38 38) u102 102),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2313,Z5741,Z2313,Z2313⟩,⟨Z3087,Z6571,Z3087,Z3087⟩⟩,⟨⟨Z676,Z4136,(R Z7351 u94 94),Z676⟩,⟨Z1493,Z5145,Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z5958 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R Z6749 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R (R Z6912 u82 82) u108 108),(R u1 Z36 1)⟩,⟨Z939,Z4492,(R Z7691 u94 94),Z939⟩,⟨(R u52 Z1821 52),(R Z5303 u84 84),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6182 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3661,(R Z7108 u74 74),Z244⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4763,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2112 106),Z5594,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),Z6428,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z455 u74 74),Z3830,(R Z7237 u82 82),(R Z455 u74 74)⟩,⟨Z1369,(R Z5059 u84 84),Z1369,Z1369⟩,⟨Z2347,Z5766,Z2347,Z2347⟩,⟨(R u63 Z3136 63),Z6623,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4196 u84 84),(R Z7434 u94 94),(R Z721 u94 94)⟩,⟨(R Z1521 u22 22),(R (R Z5163 u38 38) u102 102),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6023,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨(R u63 Z3267 63),Z6770,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3522,Z6980,(R u1 Z90 1)⟩,⟨Z978,(R (R Z4554 u38 38) u102 102),(R (R Z7723 u94 94) u108 108),Z978⟩,⟨(R Z1892 u38 38),Z5446,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6211 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3706,(R Z7131 u74 74),(R Z295 u102 102)⟩,⟨Z1268,Z4799,Z1268,Z1268⟩,⟨Z2191,Z5655,Z2191,Z2191⟩,⟨(R u106 Z3007 106),(R Z6474 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3868,(R Z7264 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,(R (R Z5093 u38 38) u102 102),Z1399,Z1399⟩,⟨(R u106 Z2387 106),(R (R Z5795 u38 38) u102 102),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3185,(R Z6683 u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z744 79),(R Z4236 u84 84),(R (R Z7583 u94 94) u108 108),(R u79 Z744 79)⟩,⟨Z1622,(R Z5223 u84 84),Z1622,Z1622⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6071,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨(R u127 Z3299 127),(R Z6813 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R (R (R Z7042 u74 74) u82 82) u94 94),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R (R Z4610 u38 38) u102 102),Z7793,(R u86 Z1052 86)⟩,⟨Z1990,Z5510,Z1990,Z1990⟩,⟨(R u88 Z2889 88),Z6248,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3746,(R Z7176 u82 82),(R u79 Z346 79)⟩,⟨Z1296,Z4838,Z1296,Z1296⟩,⟨(R Z2240 u108 108),Z5711,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),Z6536,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z3982 u84 84),(R Z7321 u94 94),(R u15 Z619 15)⟩,⟨Z1433,(R (R Z5118 u38 38) u102 102),Z1433,Z1433⟩,⟨(R Z2475 u40 40),Z5824,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3217,Z6727,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z766 15),Z4374,(R Z7633 u94 94),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u52 Z2667 52),(R Z6112 u74 74),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3345,Z6846,Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,(R Z6891 u74 74),(R u65 Z22 65)⟩,⟨Z878,(R (R Z4434 u38 38) u102 102),Z7666,Z878⟩,⟨Z1796,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1796,Z1796⟩,⟨(R u113 Z2733 113),(R (R Z6152 u74 74) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3620,(R (R Z7071 u74 74) u94 94),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),Z4716,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5550,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6336,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z3797,(R Z7221 u82 82),Z406⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R Z4875 u38 38) u102 102),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2321,Z5749,Z2321,Z2321⟩,⟨Z3101,(R Z6584 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z685,Z4152,(R Z7357 u108 108),Z685⟩,⟨(R Z1497 u94 94),Z5149,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),Z5968,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R Z6754 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z6921 u94 94),(R u1 Z40 1)⟩,⟨Z960,Z4506,(R Z7696 u94 94),Z960⟩,⟨(R u52 Z1828 52),(R Z5309 u84 84),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u86 Z2783 86),(R (R Z6190 u82 82) u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3668,(R Z7114 u74 74),(R Z268 u22 22)⟩,⟨Z1236,(R Z4770 u84 84),Z1236,Z1236⟩,⟨(R u106 Z2119 106),Z5606,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2991 u42 42),Z6436,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3842,(R (R Z7242 u82 82) u94 94),(R (R Z482 u12 12) u42 42)⟩,⟨Z1376,(R Z5063 u84 84),Z1376,Z1376⟩,⟨Z2358,Z5777,Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R Z6655 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4201 u84 84),Z7444,(R u15 Z727 15)⟩,⟨(R Z1526 u22 22),Z5185,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2546 49),(R Z6031 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),Z6777,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3539,(R Z6986 u94 94),(R u1 Z101 1)⟩,⟨(R u52 Z985 52),Z4576,(R Z7732 u94 94),(R u52 Z985 52)⟩,⟨Z1897,(R (R Z5464 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R (R Z6216 u82 82) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3726,(R (R Z7140 u74 74) u108 108),(R u15 Z309 15)⟩,⟨Z1283,Z4815,Z1283,Z1283⟩,⟨Z2198,Z5662,Z2198,Z2198⟩,⟨(R u106 Z3011 106),(R Z6494 u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z555 79),Z3876,(R Z7281 u82 82),(R u79 Z555 79)⟩,⟨Z1407,Z5103,Z1407,Z1407⟩,⟨Z2401,(R (R Z5805 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3195,Z6695,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z748 79),(R Z4244 u84 84),Z7588,(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),(R Z5229 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z6087,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3318,Z6828,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z153,Z3585,(R (R Z7047 u74 74) u82 82),Z153⟩,⟨(R u86 Z1059 86),(R (R Z4616 u38 38) u102 102),(R Z7845 u108 108),(R u86 Z1059 86)⟩,⟨(R u104 Z2006 104),Z5522,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6260,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3758,(R Z7180 u82 82),(R Z375 u40 40)⟩,⟨Z1300,Z4848,Z1300,Z1300⟩,⟨Z2250,Z5715,Z2250,Z2250⟩,⟨(R u127 Z3056 127),Z6547,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4002,(R Z7332 u94 94),(R u15 Z634 15)⟩,⟨Z1447,Z5128,Z1447,Z1447⟩,⟨(R Z2479 u40 40),Z5857,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3226 u94 94),(R Z6735 u74 74),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4386 u38 38) u102 102),(R (R Z7638 u94 94) u108 108),(R u79 Z786 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5258 u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u52 Z2671 52),(R Z6123 u74 74),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3357,(R Z6851 u108 108),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,Z6861,(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4399,Z7644,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u106 Z1753 106),(R Z5265 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2705 49),(R Z6131 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3598,(R Z7055 u74 74),(R Z167 u12 12)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4648,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2029,Z5531,Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6280,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3763,(R Z7187 u82 82),(R u88 Z382 88)⟩,⟨Z1305,Z4855,Z1305,Z1305⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z5721 u38 38) u102 102),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3068,Z6555,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),Z4032,Z7342,(R u79 Z656 79)⟩,⟨Z1465,Z5136,Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z5870,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),(R Z6740 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3452,(R Z6901 u82 82),(R u65 Z27 65)⟩,⟨Z888,Z4454,(R Z7680 u108 108),Z888⟩,⟨Z1812,(R Z5286 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R Z6164 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R (R Z7096 u74 74) u94 94),(R u65 Z226 65)⟩,⟨Z1181,Z4730,Z1181,Z1181⟩,⟨Z2095,(R (R Z5556 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z6408 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3814,(R Z7228 u82 82),(R u1 Z424 1)⟩,⟨Z1350,Z4892,Z1350,Z1350⟩,⟨Z2330,(R (R Z5755 u38 38) u102 102),Z2330,Z2330⟩,⟨(R (R Z3121 u108 108) u116 116),Z6599,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z694,Z4168,Z7394,Z694⟩,⟨Z1506,Z5155,Z1506,Z1506⟩,⟨(R u113 Z2534 113),Z5995,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),(R Z6760 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z6970,(R u1 Z45 1)⟩,⟨(R Z965 u84 84),(R (R Z4520 u38 38) u102 102),(R Z7703 u94 94),(R Z965 u84 84)⟩,⟨(R u104 Z1845 104),Z5421,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u86 Z2797 86),(R Z6196 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z275,Z3686,(R (R Z7120 u74 74) u94 94),Z275⟩,⟨Z1257,(R (R (R Z4775 u38 38) u84 84) u102 102),Z1257,Z1257⟩,⟨(R u106 Z2170 106),(R (R Z5623 u38 38) u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2998,(R Z6449 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z524 15),Z3849,(R Z7248 u82 82),(R u15 Z524 15)⟩,⟨Z1390,(R Z5069 u84 84),Z1390,Z1390⟩,⟨(R u106 Z2375 106),Z5786,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3163 127),Z6670,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4216 u84 84),(R Z7481 u108 108),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5191,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6043,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),Z6787,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3557,(R Z6996 u108 108),(R u65 Z116 65)⟩,⟨Z1038,(R (R Z4600 u38 38) u102 102),Z7746,Z1038⟩,⟨(R Z1918 u102 102),(R (R Z5477 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6230 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3733,(R (R Z7158 u74 74) u108 108),(R u79 Z328 79)⟩,⟨Z1289,Z4823,Z1289,Z1289⟩,⟨Z2215,(R (R Z5678 u38 38) u102 102),Z2215,Z2215⟩,⟨(R u63 Z3024 63),(R Z6511 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z3882,(R Z7292 u82 82),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1421,Z5110,Z1421,Z1421⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5810 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,(R Z6713 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),(R Z4251 u84 84),Z7611,(R u79 Z753 79)⟩,⟨Z1659,(R Z5236 u84 84),Z1659,Z1659⟩,⟨(R u52 Z2653 52),(R (R Z6102 u74 74) u82 82),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3323,(R (R Z6834 u94 94) u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3395,Z6879,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4410,Z7650,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1770,(R Z5269 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2713 49),(R Z6139 u74 74),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3613,(R Z7059 u74 74),(R u76 Z182 76)⟩,⟨Z1142,Z4688,Z1142,Z1142⟩,⟨(R u104 Z2064 104),Z5536,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2929 49),Z6292,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3769,(R Z7192 u82 82),(R u88 Z391 88)⟩,⟨Z1310,Z4863,Z1310,Z1310⟩,⟨Z2303,Z5731,Z2303,Z2303⟩,⟨(R u52 Z3082 52),Z6566,(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u79 Z660 79),Z4048,(R Z7347 u94 94),(R u79 Z660 79)⟩,⟨Z1490,Z5140,Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z5915,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3245 63),(R Z6746 u74 74),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R Z6907 u82 82),(R u65 Z32 65)⟩,⟨Z934,Z4470,Z7687,Z934⟩,⟨Z1817,(R Z5299 u84 84),Z1817,Z1817⟩,⟨Z2764,(R Z6172 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z3647,(R (R Z7102 u74 74) u108 108),(R u65 Z237 65)⟩,⟨(R u88 Z1217 88),Z4756,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2107 u42 42),Z5583,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2972,Z6416,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R (R Z7233 u82 82) u108 108),(R u65 Z449 65)⟩,⟨Z1363,Z4898,Z1363,Z1363⟩,⟨Z2343,(R (R Z5759 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u63 Z3125 63),(R Z6611 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4178,Z7424,(R (R Z718 u74 74) u94 94)⟩,⟨Z1513,(R (R Z5160 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2538 113),(R Z6011 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),Z6767,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3517,Z6976,(R (R Z87 u74 74) u82 82)⟩,⟨Z972,Z4542,(R (R Z7718 u94 94) u108 108),Z972⟩,⟨(R (R Z1868 u108 108) u116 116),Z5430,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u63 Z2814 63),(R Z6202 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3701,(R (R Z7126 u74 74) u94 94),(R u86 Z285 86)⟩,⟨Z1264,(R Z4780 u84 84),Z1264,Z1264⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5652,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3004,Z6455,Z3004,Z3004⟩⟩,⟨⟨(R Z536 u12 12),Z3861,(R Z7256 u82 82),(R Z536 u12 12)⟩,⟨Z1395,Z5088,Z1395,Z1395⟩,⟨(R u106 Z2381 106),(R (R Z5792 u38 38) u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3175,(R Z6675 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z741 15),(R Z4230 u84 84),Z7577,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6063,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨(R u127 Z3296 127),(R Z6807 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,(R (R Z7038 u74 74) u82 82),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R (R Z4606 u38 38) u102 102),(R Z7762 u108 108),(R Z1048 u22 22)⟩,⟨Z1923,Z5484,Z1923,Z1923⟩,⟨(R u52 Z2860 52),Z6242,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u79 Z341 79),Z3741,(R Z7172 u74 74),(R u79 Z341 79)⟩,⟨Z1293,Z4834,Z1293,Z1293⟩,⟨(R Z2236 u108 108),Z5706,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3035 63),(R Z6531 u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3886,Z7299,(R (R u76 Z616 76) u108 108)⟩,⟨Z1427,Z5115,Z1427,Z1427⟩,⟨Z2454,(R (R Z5814 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3211,Z6721,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4336 u38 38) u102 102),(R Z7626 u108 108),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5246 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 Z2664 52),(R Z6107 u74 74),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3327,Z6839,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R Z6888 u74 74),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4426,Z7658,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1788,(R Z5276 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2727 113),(R Z6148 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,(R Z7066 u74 74),(R u1 Z195 1)⟩,⟨(R Z1153 u24 24),Z4704,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2075 104),(R (R Z5542 u38 38) u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2940 113),Z6316,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3793,(R (R Z7216 u82 82) u94 94),(R u88 Z396 88)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4872 u38 38) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2317,Z5745,Z2317,Z2317⟩,⟨(R u52 Z3088 52),Z6579,(R u52 Z3088 52),(R u52 Z3088 52)⟩⟩,⟨⟨Z678,Z4138,(R Z7352 u94 94),Z678⟩,⟨(R Z1494 u94 94),Z5146,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),(R Z5959 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R Z6751 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z6917,(R u1 Z37 1)⟩,⟨Z940,Z4498,(R (R Z7692 u94 94) u108 108),Z940⟩,⟨Z1822,(R Z5306 u84 84),Z1822,Z1822⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6184 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z247,Z3663,(R Z7109 u74 74),Z247⟩,⟨(R u88 Z1228 88),Z4764,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2113 106),(R (R Z5599 u38 38) u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2988 u42 42),(R Z6430 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z465,Z3831,(R (R Z7238 u82 82) u94 94),Z465⟩,⟨Z1370,(R Z5060 u84 84),Z1370,Z1370⟩,⟨Z2348,Z5774,Z2348,Z2348⟩,⟨(R u63 Z3137 63),Z6626,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4197 u84 84),(R Z7436 u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1522 u22 22),(R (R Z5164 u38 38) u102 102),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6026,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨(R u63 Z3268 63),Z6771,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,Z6981,(R u1 Z91 1)⟩,⟨(R u52 Z979 52),(R (R Z4556 u38 38) u102 102),(R (R Z7725 u94 94) u108 108),(R u52 Z979 52)⟩,⟨(R Z1893 u38 38),Z5454,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6212 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3719,(R (R Z7132 u74 74) u108 108),Z300⟩,⟨Z1273,Z4808,Z1273,Z1273⟩,⟨Z2192,Z5659,Z2192,Z2192⟩,⟨(R u106 Z3008 106),(R Z6476 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3873,(R (R Z7267 u82 82) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,Z5094,Z1401,Z1401⟩,⟨Z2390,(R (R Z5802 u38 38) u102 102),Z2390,Z2390⟩,⟨Z3188,(R Z6686 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z745 79),(R Z4238 u84 84),(R Z7584 u94 94),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R Z5224 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),Z6079,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3300 127),Z6817,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z139,Z3577,(R (R Z7043 u74 74) u82 82),Z139⟩,⟨(R u86 Z1053 86),(R (R Z4612 u38 38) u102 102),(R Z7810 u108 108),(R u86 Z1053 86)⟩,⟨(R Z2001 u40 40),(R (R Z5512 u38 38) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6252 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z349,Z3747,(R (R Z7177 u82 82) u94 94),Z349⟩,⟨Z1297,(R (R Z4840 u38 38) u102 102),Z1297,Z1297⟩,⟨Z2241,Z5712,Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z6538,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z3984 u84 84),Z7322,(R u15 Z621 15)⟩,⟨(R u76 Z1436 76),Z5123,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2476 u40 40),Z5828,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3220,(R (R Z6731 u74 74) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z767 15),Z4378,(R Z7634 u94 94),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 Z2668 52),(R Z6118 u74 74),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3351,Z6847,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R Z6892 u74 74),(R u65 Z23 65)⟩,⟨Z879,(R (R Z4436 u38 38) u102 102),(R Z7673 u108 108),Z879⟩,⟨Z1797,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1797,Z1797⟩,⟨(R u113 Z2738 113),(R Z6155 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R Z7076 u74 74),(R u1 Z206 1)⟩,⟨(R u88 Z1159 88),Z4720,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5551 u38 38) u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2952 113),Z6346,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R (R Z7222 u82 82) u108 108),(R u1 Z408 1)⟩,⟨Z1341,Z4878,Z1341,Z1341⟩,⟨Z2326,Z5750,Z2326,Z2326⟩,⟨Z3110,Z6587,Z3110,Z3110⟩⟩,⟨⟨Z688,(R (R Z4154 u38 38) u102 102),Z7360,Z688⟩,⟨Z1499,Z5151,Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z5985 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z6755 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z6922,(R u1 Z41 1)⟩,⟨Z961,Z4516,(R Z7697 u94 94),Z961⟩,⟨(R u52 Z1832 52),(R Z5310 u84 84),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u86 Z2788 86),(R (R Z6191 u82 82) u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3670,(R Z7116 u74 74),(R (R Z270 u22 22) u38 38)⟩,⟨Z1242,(R Z4771 u84 84),Z1242,Z1242⟩,⟨Z2128,(R (R Z5608 u38 38) u102 102),Z2128,Z2128⟩,⟨Z2992,Z6445,Z2992,Z2992⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3843,(R (R (R Z7243 u82 82) u94 94) u108 108),(R (R Z483 u12 12) u42 42)⟩,⟨Z1381,(R (R (R Z5064 u38 38) u84 84) u102 102),Z1381,Z1381⟩,⟨Z2364,Z5779,Z2364,Z2364⟩,⟨(R u127 Z3152 127),(R Z6656 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4202 u84 84),Z7445,(R u15 Z728 15)⟩,⟨Z1553,Z5187,Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R Z6032 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),Z6778,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,(R (R Z6987 u94 94) u108 108),(R u1 Z103 1)⟩,⟨(R u52 Z986 52),Z4578,(R Z7736 u108 108),(R u52 Z986 52)⟩,⟨Z1911,Z5465,Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R Z6219 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3727,(R Z7144 u74 74),(R u15 Z315 15)⟩,⟨Z1285,(R (R Z4817 u38 38) u102 102),Z1285,Z1285⟩,⟨Z2199,(R (R Z5663 u38 38) u102 102),Z2199,Z2199⟩,⟨Z3013,(R Z6495 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z556 79),Z3878,(R (R Z7283 u82 82) u108 108),(R u79 Z556 79)⟩,⟨Z1409,Z5104,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5806 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,Z6699,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z749 79),(R Z4246 u84 84),(R Z7592 u108 108),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),(R Z5231 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z6088,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3319,(R Z6829 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z160,Z3589,(R (R (R Z7048 u74 74) u82 82) u108 108),Z160⟩,⟨Z1063,(R (R Z4618 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u104 Z2007 104),(R (R Z5523 u38 38) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6264,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3759,(R Z7182 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1301,Z4849,Z1301,Z1301⟩,⟨Z2259,Z5716,Z2259,Z2259⟩,⟨(R u127 Z3057 127),Z6548,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4006,Z7333,(R u79 Z645 79)⟩,⟨Z1452,(R (R Z5129 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u104 Z2494 104),Z5860,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3227 u94 94),(R Z6736 u74 74),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4387 u38 38) u102 102),(R Z7639 u94 94),(R u79 Z787 79)⟩,⟨(R Z1735 u38 38),(R (R (R Z5259 u38 38) u84 84) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2672 52),(R Z6124 u74 74),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3359,Z6852,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R Z6874 u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z793 79),Z4400,Z7646,(R u79 Z793 79)⟩,⟨(R u106 Z1758 106),(R Z5266 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2706 49),(R Z6132 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3601,(R Z7056 u74 74),(R u76 Z172 76)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4674,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u104 Z2061 104),Z5532,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2921 49),Z6288,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3764,(R Z7189 u82 82),(R u88 Z385 88)⟩,⟨Z1306,Z4857,Z1306,Z1306⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z5722 u38 38) u102 102),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3071,Z6556,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),Z4036,(R Z7343 u94 94),(R u79 Z657 79)⟩,⟨Z1469,Z5137,Z1469,Z1469⟩,⟨(R u49 Z2511 49),Z5871,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3235 63),(R Z6742 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3454,(R Z6904 u82 82),(R u65 Z28 65)⟩,⟨(R Z889 u22 22),Z4456,(R Z7681 u108 108),(R Z889 u22 22)⟩,⟨Z1813,(R Z5287 u84 84),Z1813,Z1813⟩,⟨Z2750,(R Z6166 u74 74),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R Z7097 u74 74),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4732,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2102,(R (R Z5557 u38 38) u102 102),Z2102,Z2102⟩,⟨Z2961,Z6410,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),Z3816,(R Z7229 u82 82),(R u1 Z426 1)⟩,⟨Z1356,Z4894,Z1356,Z1356⟩,⟨Z2339,(R (R Z5756 u38 38) u102 102),Z2339,Z2339⟩,⟨(R (R Z3122 u108 108) u116 116),Z6600,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z695,Z4170,(R Z7412 u94 94),Z695⟩,⟨Z1507,Z5156,Z1507,Z1507⟩,⟨(R u113 Z2535 113),Z5996,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R Z6762 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R Z6971 u94 94),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z4530,(R Z7704 u94 94),(R Z966 u84 84)⟩,⟨Z1848,Z5423,Z1848,Z1848⟩,⟨(R Z2800 u102 102),(R Z6198 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u86 Z276 86),Z3688,(R (R Z7122 u74 74) u94 94),(R u86 Z276 86)⟩,⟨Z1259,(R Z4776 u84 84),Z1259,Z1259⟩,⟨(R u106 Z2179 106),(R (R Z5624 u38 38) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3001 106),(R Z6450 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z529 15),Z3854,(R Z7249 u82 82),(R u15 Z529 15)⟩,⟨Z1392,(R Z5070 u84 84),Z1392,Z1392⟩,⟨Z2377,Z5788,Z2377,Z2377⟩,⟨(R u127 Z3164 127),Z6671,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z7482 u108 108),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5192,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),Z6052,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3293 127),(R Z6788 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,(R Z7004 u108 108),(R u65 Z117 65)⟩,⟨(R Z1044 u22 22),(R (R Z4602 u38 38) u102 102),(R Z7754 u108 108),(R Z1044 u22 22)⟩,⟨(R Z1919 u102 102),(R (R Z5478 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6231 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3735,(R Z7162 u74 74),(R u79 Z334 79)⟩,⟨Z1290,Z4825,Z1290,Z1290⟩,⟨Z2229,(R (R Z5679 u38 38) u102 102),Z2229,Z2229⟩,⟨(R u63 Z3025 63),(R (R Z6514 u94 94) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3883,Z7294,(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u76 Z1423 76),Z5111,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5811 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3203,(R Z6714 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z754 79),(R Z4252 u84 84),(R Z7618 u108 108),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5237 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 Z2654 52),(R (R Z6103 u74 74) u82 82),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3324,(R Z6835 u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3397,Z6880,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4419,Z7651,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1785,(R Z5272 u84 84),Z1785,Z1785⟩,⟨(R u49 Z2717 49),(R Z6140 u74 74),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3614,(R Z7060 u74 74),(R u76 Z185 76)⟩,⟨Z1145,Z4692,Z1145,Z1145⟩,⟨(R u104 Z2065 104),Z5538,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2930 49),(R Z6307 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3771,(R Z7194 u82 82),(R u104 Z392 104)⟩,⟨Z1311,Z4864,Z1311,Z1311⟩,⟨Z2304,Z5739,Z2304,Z2304⟩,⟨(R u52 Z3085 52),Z6567,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨Z669,(R Z4122 u84 84),(R (R Z7348 u94 94) u108 108),Z669⟩,⟨Z1491,Z5142,Z1491,Z1491⟩,⟨(R u49 Z2522 49),Z5955,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3247 63),(R Z6747 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z6908 u82 82),(R u65 Z34 65)⟩,⟨Z935,(R (R Z4478 u38 38) u102 102),(R Z7688 u94 94),Z935⟩,⟨Z1818,(R Z5301 u84 84),Z1818,Z1818⟩,⟨(R Z2775 u22 22),(R Z6174 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3649,(R Z7106 u74 74),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4757,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2108 u42 42),Z5585,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2976,Z6420,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),Z3827,(R Z7234 u82 82),(R u65 Z450 65)⟩,⟨Z1364,Z4900,Z1364,Z1364⟩,⟨Z2344,(R (R Z5760 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6615,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z719 u74 74),Z4182,Z7426,(R Z719 u74 74)⟩,⟨Z1516,(R (R Z5161 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6015,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),(R Z6768 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3519,(R Z6977 u108 108),Z88⟩,⟨Z973,Z4544,(R Z7721 u94 94),Z973⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R Z6203 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3703,(R (R Z7127 u74 74) u94 94),(R u86 Z287 86)⟩,⟨Z1265,(R Z4782 u84 84),Z1265,Z1265⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5653,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u106 Z3005 106),Z6460,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3864,(R (R Z7260 u82 82) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1396,Z5090,Z1396,Z1396⟩,⟨Z2384,(R (R Z5793 u38 38) u102 102),Z2384,Z2384⟩,⟨Z3177,(R Z6676 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),(R Z4232 u84 84),(R Z7578 u94 94),(R u79 Z742 79)⟩,⟨Z1606,(R Z5214 u84 84),Z1606,Z1606⟩,⟨Z2594,Z6067,Z2594,Z2594⟩,⟨(R u127 Z3297 127),Z6808,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R (R Z7040 u74 74) u82 82),(R u65 Z128 65)⟩,⟨Z1049,(R (R Z4607 u38 38) u102 102),Z7764,Z1049⟩,⟨Z1977,Z5504,Z1977,Z1977⟩,⟨(R u52 Z2870 52),Z6243,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u79 Z343 79),Z3742,(R Z7173 u82 82),(R u79 Z343 79)⟩,⟨Z1294,Z4835,Z1294,Z1294⟩,⟨(R Z2237 u108 108),Z5707,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3036 63),(R Z6532 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R Z3939 u38 38) u102 102),Z7303,(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u76 Z1430 76),Z5116,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2466,(R (R Z5815 u38 38) u102 102),Z2466,Z2466⟩,⟨Z3214,Z6722,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z761 15),Z4356,Z7629,(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5247 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 Z2665 52),(R Z6108 u74 74),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3328,Z6840,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R Z6889 u74 74),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4430,Z7659,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1789,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2731 113),(R (R Z6150 u74 74) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3618,(R Z7067 u74 74),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),Z4710,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2076 104),Z5547,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2943 113),(R Z6330 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3794,(R Z7217 u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z4873 u38 38) u102 102),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2318,Z5747,Z2318,Z2318⟩,⟨(R u52 Z3091 52),Z6580,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨Z682,Z4142,Z7353,Z682⟩,⟨(R Z1495 u94 94),Z5147,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),(R Z5960 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),(R Z6752 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,Z6919,(R u1 Z38 1)⟩,⟨Z941,Z4500,(R Z7693 u94 94),Z941⟩,⟨(R u52 Z1826 52),(R Z5307 u84 84),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6186 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3665,(R Z7112 u74 74),Z249⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4765,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2115 106),Z5604,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2989 u42 42),(R Z6432 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z480 u12 12),Z3832,(R (R Z7239 u82 82) u94 94),(R Z480 u12 12)⟩,⟨Z1371,(R Z5061 u84 84),Z1371,Z1371⟩,⟨Z2351,Z5775,Z2351,Z2351⟩,⟨(R u63 Z3138 63),Z6627,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4198 u84 84),(R (R Z7439 u94 94) u108 108),(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1524 u22 22),Z5180,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6027,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨(R u63 Z3269 63),(R Z6774 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R Z6982 u94 94),(R u1 Z92 1)⟩,⟨(R u52 Z980 52),Z4565,(R (R Z7726 u94 94) u108 108),(R u52 Z980 52)⟩,⟨(R Z1894 u38 38),(R (R Z5455 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z6214 u82 82) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3724,(R Z7135 u74 74),(R u15 Z305 15)⟩,⟨Z1280,Z4810,Z1280,Z1280⟩,⟨Z2193,Z5660,Z2193,Z2193⟩,⟨Z3009,Z6477,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z550 79),Z3874,(R Z7271 u82 82),(R u79 Z550 79)⟩,⟨Z1403,Z5098,Z1403,Z1403⟩,⟨(R u106 Z2393 106),(R (R Z5803 u38 38) u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3190,(R Z6687 u108 108),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z746 79),(R Z4240 u84 84),(R Z7586 u94 94),(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),(R Z5225 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6082 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3316,(R Z6818 u94 94),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z141,Z3579,(R (R Z7044 u74 74) u82 82),Z141⟩,⟨(R u86 Z1057 86),(R (R Z4613 u38 38) u102 102),Z7817,(R u86 Z1057 86)⟩,⟨(R Z2002 u40 40),Z5520,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2899 104),Z6255,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z353,Z3749,(R Z7178 u82 82),Z353⟩,⟨Z1298,Z4844,Z1298,Z1298⟩,⟨Z2247,Z5713,Z2247,Z2247⟩,⟨(R u127 Z3050 127),Z6539,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3996,Z7324,(R u15 Z622 15)⟩,⟨(R u76 Z1439 76),Z5125,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2477,Z5853,Z2477,Z2477⟩,⟨Z3224,(R Z6732 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z768 15),Z4384,(R Z7635 u94 94),(R u15 Z768 15)⟩,⟨Z1712,(R Z5255 u84 84),Z1712,Z1712⟩,⟨(R u52 Z2669 52),(R Z6119 u74 74),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3352,Z6848,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R Z6895 u74 74),(R u65 Z24 65)⟩,⟨(R Z885 u22 22),Z4440,Z7676,(R Z885 u22 22)⟩,⟨Z1798,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1798,Z1798⟩,⟨(R u113 Z2739 113),(R Z6156 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R (R Z7077 u74 74) u108 108),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),Z4722,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5553 u38 38) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2953 113),Z6347,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3800,(R Z7223 u82 82),(R u1 Z411 1)⟩,⟨Z1343,Z4889,Z1343,Z1343⟩,⟨Z2327,Z5751,Z2327,Z2327⟩,⟨(R (R Z3118 u108 108) u116 116),Z6588,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z689,(R (R Z4156 u38 38) u102 102),Z7361,Z689⟩,⟨Z1501,Z5152,Z1501,Z1501⟩,⟨(R u113 Z2531 113),(R Z5986 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z6756 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,Z6924,(R u1 Z42 1)⟩,⟨Z962,(R (R Z4517 u38 38) u102 102),(R Z7699 u94 94),Z962⟩,⟨Z1833,(R Z5312 u84 84),Z1833,Z1833⟩,⟨Z2790,(R (R Z6192 u82 82) u94 94),Z2790,Z2790⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3680,(R Z7117 u74 74),(R (R Z271 u22 22) u38 38)⟩,⟨Z1247,(R Z4772 u84 84),Z1247,Z1247⟩,⟨Z2135,Z5615,Z2135,Z2135⟩,⟨(R u106 Z2994 106),Z6446,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z484 u42 42),Z3845,(R (R Z7244 u82 82) u94 94),(R Z484 u42 42)⟩,⟨Z1382,(R Z5065 u84 84),Z1382,Z1382⟩,⟨(R (R Z2369 u38 38) u42 42),Z5781,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3153 127),Z6659,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4206 u84 84),(R Z7448 u108 108),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5188,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6034 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),(R Z6782 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,(R Z6991 u94 94),(R u1 Z104 1)⟩,⟨(R u52 Z990 52),Z4584,Z7737,(R u52 Z990 52)⟩,⟨Z1912,Z5469,Z1912,Z1912⟩,⟨(R u127 Z2846 127),(R Z6220 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3729,(R (R Z7147 u74 74) u108 108),(R u15 Z317 15)⟩,⟨Z1286,Z4820,Z1286,Z1286⟩,⟨Z2203,Z5671,Z2203,Z2203⟩,⟨Z3018,(R Z6496 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z3879,(R (R Z7285 u82 82) u108 108),(R u79 Z557 79)⟩,⟨Z1412,Z5105,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5807 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,Z6700,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z750 79),(R Z4248 u84 84),Z7595,(R u79 Z750 79)⟩,⟨(R u88 Z1649 88),(R Z5232 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2636 113),Z6095,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,(R Z6830 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z164,Z3591,(R (R Z7049 u74 74) u82 82),Z164⟩,⟨Z1075,(R (R Z4620 u38 38) u102 102),Z1075,Z1075⟩,⟨(R u104 Z2009 104),Z5526,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,Z6270,Z2912,Z2912⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3760,(R (R Z7183 u82 82) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1302,(R (R Z4850 u38 38) u102 102),Z1302,Z1302⟩,⟨(R Z2263 u42 42),(R (R Z5717 u38 38) u102 102),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6549 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4014 u38 38) u102 102),(R Z7338 u108 108),(R u79 Z646 79)⟩,⟨Z1455,Z5132,Z1455,Z1455⟩,⟨(R u104 Z2495 104),Z5864,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3228 u94 94),(R (R Z6737 u74 74) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4388 u38 38) u102 102),(R Z7641 u94 94),(R u79 Z788 79)⟩,⟨(R Z1736 u42 42),(R Z5260 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2673 52),(R (R Z6126 u74 74) u94 94),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3372,Z6854,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38759 ok38759)
