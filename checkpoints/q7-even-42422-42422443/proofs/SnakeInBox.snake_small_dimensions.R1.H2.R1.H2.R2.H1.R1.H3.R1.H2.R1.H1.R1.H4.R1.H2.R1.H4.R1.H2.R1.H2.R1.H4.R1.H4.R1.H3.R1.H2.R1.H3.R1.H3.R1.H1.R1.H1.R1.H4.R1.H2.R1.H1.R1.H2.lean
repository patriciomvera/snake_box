import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s33669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 945863680062013508) (lf 57349)) (node (lf 1324114369164197927) (lf 6862999522521609830416) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1062962225558880396) (lf 7084387492795500675124) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040714415) (lf 14496292952) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731907717) (lf 864780748316999696) (lf 1099008059235991656) (lf 9731907717)) (node (lf 133602945179827) (lf 136351119769646) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215052822) (lf 9150593972437638709312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 7453376393276635529224) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784716) (lf 112161125400620) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581243) (lf 136354475212896) (lf 1581243) (lf 1581243)) (node (lf 12839366271999406669900) (lf 1004384090159480844) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 9445859000902036996286) (lf 129751768203276) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111115) (lf 112163272949836) (lf 14698111115) (lf 14698111115)) (node (lf 1646665) (lf 963869282075574316) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1062954526829281322) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 7305793449980110340134) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3162467) (lf 129755660517446) (lf 1597575)) (node (lf 10994736881380318609451) (lf 7600959357463881646096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8781650092016033906830) (lf 8855337974269622157364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 122609640112210) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 548908) (lf 13624369291) (lf 13624369291)) (node (lf 7852171315) (lf 131953610063926) (lf 7852171315) (lf 7852171315)) (node (lf 1777753) (lf 927853679062138956) (lf 1777753) (lf 1777753)) (node (lf 140754200477940) (lf 129751499767816) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10134659219) (lf 819754099167117364) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 8043591149838238384156) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537184) (lf 945860934504169484) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248821441) (lf 7969741118750436147220) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805813389) (lf 117660831105108) (lf 10805813389) (lf 10805813389)) (node (lf 118760746303684) (lf 105558753935404) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282160193960349040712) (lf 1062954527366152242) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211577) (lf 9002812842170206535722) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 972888576361168970) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 10469343260) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 7379562420672666271798) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 7969624018563054534664) (lf 16309182643) (lf 16309182643))) (node (node (lf 112709673787531) (lf 14362632278) (lf 112709673787531) (lf 112709673787531)) (node (lf 30239992635415) (lf 131954281152576) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043081) (lf 1080983764853276756) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846250203) (lf 7969660049559096819724) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645083369476) (lf 1008913531129298998) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926681079912863791333380) (lf 8043681221830785957916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1004411578487455764) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 7969876226739257507860) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 85771570872336) (lf 1269911) (lf 1269911)) (node (lf 129206509478091) (lf 963882476215304236) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250155) (lf 1062957277017636932) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 8707836073776157229098) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 15838576744) (lf 11208302727)) (node (lf 12953444497) (lf 13690830892) (lf 12953444497) (lf 12953444497)) (node (lf 64327672078421) (lf 8855337980866691924032) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641205941) (lf 93467615510536) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301723147) (lf 927831143905607708) (lf 5301723147) (lf 5301723147)) (node (lf 1405189058732671028) (lf 13825114190) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 138003407855771) (lf 801715506838388744) (lf 138003407855771) (lf 138003407855771)) (node (lf 909407) (lf 107761535320076) (lf 909407) (lf 909407))) (node (node (lf 14429642887) (lf 1116994973108994106) (lf 14429642887) (lf 14429642887)) (node (lf 98530627489893313900199942) (lf 8265105201110486532124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852597349) (lf 12819152934) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 9932963860) (lf 3473693) (lf 3473693))) (node (node (lf 10805813393) (lf 702640712344371216) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 8855247898978539700270) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 1098987173548294214) (lf 16175177933) (lf 16175177933)) (node (lf 3440975) (lf 1062947375842918450) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 90119) (lf 3244381) (lf 972885278631592004) (lf 90119)) (node (lf 11745419399) (lf 7600869285471334072336) (lf 11745419399) (lf 11745419399)) (node (lf 43435743043599) (lf 8855274923874838855732) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926084186217) (lf 852031) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1138699) (lf 927831143100301328) (lf 1138699) (lf 1138699)) (node (lf 133603213631667) (lf 112162266251316) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415303) (lf 8855355999663247949896) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147509) (lf 891787499989942280) (lf 8121147509) (lf 8121147509))) (node (node (lf 9731956877) (lf 119857706909740) (lf 9731956877) (lf 9731956877)) (node (lf 12953493661) (lf 918820090991181852) (lf 12953493661) (lf 12953493661)) (node (lf 1826911) (lf 1004396184787566604) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 972854491500707852) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237069837) (lf 1008918477656555596) (lf 51129237069837) (lf 51129237069837)) (node (lf 57730333745223) (lf 864791188308672556) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 882803389875388466) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 108862791794726) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3309923) (lf 972886378143219782) (lf 1335443)) (node (lf 129204361715851) (lf 9150503874056812068880) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026216531) (lf 8855355988668131672116) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332435) (lf 118760074346584) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944059559947) (lf 12080930868) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852171285) (lf 112162668904506) (lf 7852171285) (lf 7852171285)) (node (lf 53332287348809) (lf 8265123241897275113548) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754200461528) (lf 9002956938666584981512) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 12013723795) (lf 981883685752750132) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 7379535384781250838556) (lf 1597507) (lf 1597507)) (node (lf 123709958062240) (lf 105012756447244) (lf 123709958062240) (lf 123709958062240)) (node (lf 3219847) (lf 93468420816916) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 123158389325908) (lf 270359) (lf 270359)) (node (lf 118760746303624) (lf 1080969471201902636) (lf 118760746303624) (lf 118760746303624)) (node (lf 1925227) (lf 1004413780731969604) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 108863060230186) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 118761349382226) (lf 13221568645)) (node (lf 11745452175) (lf 105563585773596) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 8855301948771138011194) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 7231790284410349322248) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968418983) (lf 13422461000) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354476007638) (lf 8855446081551400173658) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056437) (lf 6272640659568023879692) (lf 2056437) (lf 2056437))) (node (node (lf 99516339626117) (lf 900822190994817082) (lf 99516339626117) (lf 99516339626117)) (node (lf 112713432342661) (lf 7896125283639350624284) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 14966489108) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 9002893894868871446548) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 105562780467216) (lf 1237135) (lf 1237135)) (node (lf 129206375243915) (lf 1117004865827602476) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722712141) (lf 909835989198389318) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227975) (lf 1062942977796407338) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 8707836095766389784658) (lf 11208417415)) (node (lf 1974417) (lf 14630469676) (lf 1974417) (lf 1974417)) (node (lf 64327403610133) (lf 8265060184905422045248) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 97865662087176) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 981874339434151964) (lf 9731956875) (lf 9731956875)) (node (lf 11584834533905444192282) (lf 14362001492) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1126021967331803290) (lf 909832137216704520) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105583) (lf 8707745985290935238668) (lf 2105583) (lf 2105583))) (node (node (lf 1946378259) (lf 927847087293972544) (lf 1946378259) (lf 1946378259)) (node (lf 118211393167559) (lf 8855446047466539712540) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693637) (lf 1004421475300212774) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 945837291782946836) (lf 3473695) (lf 3473695))) (node (node (lf 15101075617) (lf 783705503087034384) (lf 15101075617) (lf 15101075617)) (node (lf 59929625468997) (lf 864786791604420654) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 14966931530) (lf 7584211051) (lf 7584211051)) (node (lf 3162451) (lf 7969885260326791331908) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1062957271447568452) (lf 1106053)) (node (lf 8486322024707295297670) (lf 8855247882485865283600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 864790090139303988) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723052) (lf 15838576703) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033517067) (lf 981874338628845584) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 131953475846196) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 1080973869248577608) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131113) (lf 7969903241739952013320) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805715085) (lf 878301994572759086) (lf 10805715085) (lf 10805715085)) (node (lf 105565599989916) (lf 7379481341585722294300) (lf 105565599989916) (lf 105565599989916)) (node (lf 778319) (lf 1004410478438940684) (lf 778319) (lf 778319)) (node (lf 2105585) (lf 76972794019852) (lf 2105585) (lf 2105585))) (node (node (lf 85837127537679366701088780) (lf 113262784577614) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166948361) (lf 100061195714604) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 12819251250) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 118758396592166) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3260777) (lf 115462277578826) (lf 872488965)) (node (lf 1053944578863022218) (lf 981863889644453904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102157552558725185994768402) (lf 8855364995867386429492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 129757338239068) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143965709) (lf 13087752250) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322573461) (lf 136351925076026) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526963769429) (lf 9150666036628746534988) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255266875) (lf 1098953083654471688) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161436819) (lf 864791194952532022) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 7600923335263932383260) (lf 680003) (lf 680003)) (node (lf 876645) (lf 1062954524816015372) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 97866467393556) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 109956800512044) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 945863686705791044) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 115460130095146) (lf 3473729) (lf 3473729)))) (node (node (node (lf 882786900221427845) (lf 3539315) (lf 134154512400466) (lf 882786900221427845)) (node (lf 16040452239) (lf 123155772080156) (lf 16040452239) (lf 16040452239)) (node (lf 48933972369429) (lf 8265069188806141919290) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434528969722038816768052) (lf 7748299118475156291592) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 918813498284261508) (lf 16644333688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107989974220161190) (lf 136352864600136) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 122608834625599) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 7231889365801174908940) (lf 2105581) (lf 2105581))) (node (node (lf 98966046916740) (lf 107214866645050) (lf 98966046916740) (lf 98966046916740)) (node (lf 918844288368394372) (lf 927827290783072284) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990891) (lf 81370236551188) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 891794096254402580) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 119856431841296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 119852807913516) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429734148749317144620) (lf 14966898758) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490121) (lf 111062620389426) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122313) (lf 3539327) (lf 1098993765584699474) (lf 1122313)) (node (lf 63225610018867) (lf 98967723868206) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135043605) (lf 8855365002464456196160) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 7305793433487435923464) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 1080971123422527516) (lf 13892706443) (lf 13892706443)) (node (lf 12550824091) (lf 16643981396) (lf 12550824091) (lf 12550824091)) (node (lf 53332555816989) (lf 945860934235734024) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 891789699013197836) (lf 2056431) (lf 2056431))) (node (node (lf 6107127827) (lf 1080969474624847936) (lf 6107127827) (lf 6107127827)) (node (lf 118210990497927) (lf 900815587817930796) (lf 118210990497927) (lf 118210990497927)) (node (lf 827461) (lf 860285396771553322) (lf 827461) (lf 827461)) (node (lf 3195173) (lf 972858890352525332) (lf 3195173) (lf 3195173))) (node (node (lf 1466531) (lf 900799095143497744) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 9150485876150976970798) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 1062960575552520266) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 7969903274725300846660) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 115462009143366) (lf 1597573)) (node (lf 32438747504683) (lf 7600923328666862616592) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 8855301945472603127860) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248952557) (lf 16376127604) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624254603) (lf 1080953530431176720) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 9150566955237920948296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943320) (lf 115457848393736) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3422724115) (lf 963877534318641198) (lf 3422724115) (lf 3422724115)) (node (lf 1581247) (lf 7379508363183486566428) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 1004413776973873164) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 1098955282677825548) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361557) (lf 1008919577168183374) (lf 10537361557) (lf 10537361557)) (node (lf 119310502125765) (lf 918836583665713196) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642341) (lf 105015306584114) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 134151559610406) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3195245) (lf 129755928952906) (lf 1409392645)) (node (lf 59926403964941) (lf 8855419019271705673744) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 8265123228703135580212) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 5460866824533992112136) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000833945388945089052676) (lf 13691543628) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691405351) (lf 12885590080) (lf 3691405351) (lf 3691405351)) (node (lf 12691792317210438565960) (lf 8855419053356566134862) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056411) (lf 6272559594774731063308) (lf 2056411) (lf 2056411))) (node (node (lf 46732801187861) (lf 100066497560630) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728707) (lf 8855301932278463594524) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 860285395295158292) (lf 843843) (lf 843843)) (node (lf 3383707) (lf 8707664924895688933396) (lf 3383707) (lf 3383707))) (node (node (lf 1319063) (lf 1080987066810892384) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 1080973869248479276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 107764958068804) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 129753781469226) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3309941) (lf 134154915053656) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 12080021548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 9150593969139103825978) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320629) (lf 8707529810309797806088) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171471) (lf 837759151358033948) (lf 1171471) (lf 1171471)) (node (lf 4362526773) (lf 119860458373196) (lf 4362526773) (lf 4362526773)) (node (lf 104576584825608357357961242) (lf 666607518017028104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 765688908641288204) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 981870486714220572) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1098983322371915796) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 909808495569223700) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 6641530507245635469328) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 7379508373079091216430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148748914294828) (lf 108864469696582) (lf 13429734148748914294828) (lf 13429734148748914294828)) (node (lf 3260747) (lf 11946229810) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188989885118226438) (lf 89619861700624) (lf 1062968266563846232) (lf 1188989885118226438)) (node (lf 11289920815357227335731) (lf 112161863598126) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 48934106488855) (lf 8855401031261475225664) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 882780299929878536) (lf 16577880279) (lf 16577880279))) (node (node (lf 7600842263877932630150) (lf 107214866432044) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109995) (lf 123159932829786) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767885) (lf 74773770788872) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023647) (lf 115458116829196) (lf 2023647) (lf 2023647))) (node (node (lf 12550643867) (lf 1080973872671359048) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 864790088797028396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134156258156740) (lf 11409285162) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326245) (lf 1098959680724238356) (lf 3326245) (lf 3326245))) (node (node (lf 160535408902148) (lf 1008885487811002384) (lf 160535408902148) (lf 160535408902148)) (node (lf 129756131049668) (lf 1008901980485746734) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040943823) (lf 14094426194) (lf 16040943823) (lf 16040943823)) (node (lf 3211609) (lf 13154189380) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 8707809066472044118084) (lf 90117)) (node (lf 1324114368627269638) (lf 7084360451406527102992) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 129756131000460) (lf 7379535397975390371892) (lf 129756131000460) (lf 129756131000460)) (node (lf 8855513644349823500462) (lf 14967046232) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13490004101) (lf 900809545336029200) (lf 13490004101) (lf 13490004101)) (node (lf 102816485367955) (lf 100067638165556) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748167) (lf 9150666030031676768320) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150697582724241866934) (lf 108860778528776) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784712) (lf 113260637044780) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12550840477) (lf 136355548954736) (lf 12550840477) (lf 12550840477)) (node (lf 105180088500219139439820828) (lf 1004393985764278284) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658034801) (lf 134149814779916) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 963882483530252364) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964805) (lf 981883680853491756) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 1062972119015325738) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 107763280150566) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3195235) (lf 134153707094086) (lf 1204363)) (node (lf 10994736874783114616842) (lf 900799095949033488) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1728595) (lf 918833285667848244) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1062964973599031378) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 1597484) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 136351656640566) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348821) (lf 963882476215369804) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315284696) (lf 134149546344456) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403094675) (lf 837768497676632116) (lf 10403094675) (lf 10403094675)) (node (lf 1441222253865320480) (lf 8264952078723155656732) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 12987084341976450695200) (lf 1004418175020449804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 9002758786880050085908) (lf 3162371) (lf 3162371))) (node (node (lf 10537312397) (lf 119857706909780) (lf 10537312397) (lf 10537312397)) (node (lf 972888033719779464) (lf 963875879145439276) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196222757368004680) (lf 1098983324385181746) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277113) (lf 107763548586026) (lf 3277113) (lf 3277113)))) (node (node (node (lf 565253) (lf 3285391) (lf 1062960569982353482) (lf 565253)) (node (lf 11142328850567594852366) (lf 95667980976156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 900819986669961270) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 630578720796672008) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479093899) (lf 14362894422) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633258023) (lf 136352327729216) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930377) (lf 1117012562409111636) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846250171) (lf 666609716838957068) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371454885892) (lf 1080971125167358006) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97926681115941660810297348) (lf 8265042150715703230492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 909832138022010900) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 882786896999645204) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 9664036880) (lf 1269903) (lf 1269903)) (node (lf 113813212455051) (lf 981896874993221676) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772246187) (lf 1062972120760156228) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 93465468436522) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 16375513192) (lf 13355786375)) (node (lf 16174669969) (lf 13825065004) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076821) (lf 9150485886046581620800) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547829) (lf 7969759126551875895304) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154239495) (lf 927848736091652124) (lf 3154239495) (lf 3154239495)) (node (lf 171531867439156) (lf 117661569302606) (lf 171531867439156) (lf 171531867439156)) (node (lf 1126021967331868874) (lf 882810539452432392) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138689183988937637950) (lf 7969876222341210996748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 900825489529700416) (lf 14429905047) (lf 14429905047)) (node (lf 98531217785703672605851654) (lf 8855401011470265925660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 11140849702) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 129752305074196) (lf 3490077) (lf 3490077))) (node (node (lf 15100813469) (lf 8264843985735028801552) (lf 15100813469) (lf 15100813469)) (node (lf 59929625469003) (lf 7600878309163263246382) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906676941) (lf 1099000917913403462) (lf 15906676941) (lf 15906676941)) (node (lf 3457359) (lf 1098976173398753330) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 8707836088069808390212) (lf 155655)) (node (lf 15503581351) (lf 810727103401459728) (lf 15503581351) (lf 15503581351)) (node (lf 12322920488879339946054) (lf 7379562419573154644020) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577380161132323242088) (lf 1564776) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885787659) (lf 89619862028304) (lf 2885787659) (lf 2885787659)) (node (lf 133602945163411) (lf 12080283700) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441649815) (lf 9150503904843137646664) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147497) (lf 8707754990291166740488) (lf 8121147497) (lf 8121147497))) (node (node (lf 9731956873) (lf 119859854393388) (lf 9731956873) (lf 9731956873)) (node (lf 1581237) (lf 85767544471580) (lf 1581237) (lf 1581237)) (node (lf 794719) (lf 860285394758287372) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 972854492306014220) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129505521677) (lf 1008918479804039244) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933166964745) (lf 900819985864507436) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 891817741525762098) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 9002902911963730853926) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3342691) (lf 8707836089169320017990) (lf 1597587)) (node (lf 837765199679471754) (lf 927820693713305616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 927840484922605620) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 1099000919121363032) (lf 8255332403) (lf 8255332403))) (node (node (lf 42332338626571) (lf 12215148598) (lf 42332338626571) (lf 42332338626571)) (node (lf 7852171285) (lf 12482936890) (lf 7852171285) (lf 7852171285)) (node (lf 66526963769431) (lf 9150566957436944203852) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 972852293282758664) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 981891933230809140) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 837755298235498524) (lf 565315) (lf 565315)) (node (lf 140752589668512) (lf 122604942491660) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227907) (lf 8707628896098669903892) (lf 3227907) (lf 3227907))) (node (node (lf 270351) (lf 131954482479188) (lf 270351) (lf 270351)) (node (lf 118760746287240) (lf 1116998268757737516) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315742795) (lf 13154902084) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 8707755008982864412714) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 14093615186) (lf 10000375941)) (node (lf 16040452267) (lf 109961632350236) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076883) (lf 9150449853951027707962) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724918087124272316500) (lf 7305577260705321746440) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 112710479093893) (lf 15033983072) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968418967) (lf 117661166649416) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354006221000) (lf 9150593986731289870426) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056429) (lf 91268860657676) (lf 2056429) (lf 2056429))) (node (node (lf 810733704834072708) (lf 918836589504331834) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125907571875973) (lf 8043699236229295472668) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 945860935041040404) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 108861583835156) (lf 3375377) (lf 3375377))) (node (node (lf 1564823) (lf 109960827043856) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 113255335444524) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722712109) (lf 1004413780866187334) (lf 62129722712109) (lf 62129722712109)) (node (lf 3260743) (lf 107764085456946) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 9002984000946279481426) (lf 13355901063)) (node (lf 16174817425) (lf 15033172012) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045637) (lf 927847081992372288) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 801715507442368520) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 981891931620196380) (lf 9731956871) (lf 9731956871)) (node (lf 11585104751532957909018) (lf 14630469716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956382669815962) (lf 12818907144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 108861046964236) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 105564055699520) (lf 3959660571) (lf 3959660571)) (node (lf 127007486189767) (lf 9150593952646429409308) (lf 127007486189767) (lf 127007486189767)) (node (lf 893029) (lf 122606687322150) (lf 893029) (lf 893029)) (node (lf 3490079) (lf 8707809040083765051412) (lf 3490079) (lf 3490079))) (node (node (lf 1008911880453062800) (lf 810727101253910544) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 51132458639373) (lf 8855301942174068244526) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 1004418179181199434) (lf 7584211047) (lf 7584211047)) (node (lf 3227987) (lf 8707755023276515573828) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1098986069003403332) (lf 1138821)) (node (lf 1368201) (lf 7379535378184181071888) (lf 1368201) (lf 1368201)) (node (lf 113813078204559) (lf 7896071253637961613364) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723048) (lf 15839256684) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9597722763) (lf 981891930814890000) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 136351522422836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 1117002666804412488) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121131097) (lf 909801897694150664) (lf 8121131097) (lf 8121131097))) (node (node (lf 10805715081) (lf 918841538044854318) (lf 10805715081) (lf 10805715081)) (node (lf 532543) (lf 8264925057125391384604) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 891817738975625228) (lf 1843423) (lf 1843423)) (node (lf 2105569) (lf 1062926485121892364) (lf 2105569) (lf 2105569))) (node (node (lf 10478164982626875818004) (lf 963883583041880142) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 57729259970569) (lf 1008906378532012076) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720617126) (lf 11946156082) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506479) (lf 11140825126) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 118760812511306) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 1008885487811330064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 981883680853753908) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 129755190755432) (lf 16846332147) (lf 16846332147))) (node (node (lf 42334217707533) (lf 12886237248) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443154581) (lf 109964048269376) (lf 16443154581) (lf 16443154581)) (node (lf 66526426865737) (lf 981897974504915022) (lf 66526426865737) (lf 66526426865737)) (node (lf 8255135803) (lf 1062924286098735112) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 864776895999770652) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1062972117002059788) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 7748434233061047418900) (lf 3326211) (lf 3326211))) (node (node (lf 778255) (lf 1008926174237950042) (lf 778255) (lf 778255)) (node (lf 50033081278475) (lf 963880277192015916) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040960235) (lf 1004418178778546244) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 118758665027626) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3178869) (lf 14496268376) (lf 1105927)) (node (lf 96218744414351) (lf 131951865233436) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 981886979388637242) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724904574675183108148) (lf 7969660047360073564168) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 918820095555379338) (lf 16644595832) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107989974220161174) (lf 113263388508236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398278219) (lf 860264503768612872) (lf 51133398278219) (lf 51133398278219)) (node (lf 2007277) (lf 7305676342096147333132) (lf 2007277) (lf 2007277))) (node (node (lf 810733704834072708) (lf 963872585778118714) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412634141899923931268) (lf 7896134290838605381660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 105013293416468) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 891794097059708948) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 123154966773776) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 123151745450028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016382146554406048989228) (lf 945864786217418822) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162443) (lf 115460666966066) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188959098322862084) (lf 10939924496) (lf 1062964968028962898) (lf 1188959098322862084)) (node (lf 63225878454323) (lf 100067235512366) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 981890277923520576) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 107761266884616) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 1116982328255512604) (lf 11745222791) (lf 11745222791)) (node (lf 16845856947) (lf 119861129461846) (lf 16845856947) (lf 16845856947)) (node (lf 51133398294605) (lf 972882532000006152) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056415) (lf 8707754992490189996044) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 918844286085726280) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 918829986595848236) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 891817740988891178) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 8707836061681529323540) (lf 3227941) (lf 3227941))) (node (node (lf 3557138437) (lf 918813493921415184) (lf 3557138437) (lf 3557138437)) (node (lf 112713566560397) (lf 7896134300734210031662) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 1062972121162809418) (lf 16175194347) (lf 16175194347)) (node (lf 3408215) (lf 115461874925636) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 118760544075846) (lf 1138823)) (node (lf 58827026571307) (lf 8265006115321614434320) (lf 58827026571307) (lf 58827026571307)) (node (lf 999912930287337614) (lf 7600959377255090946100) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 16375513183) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476787339) (lf 1080971122617221136) (lf 11476787339) (lf 11476787339)) (node (lf 434227) (lf 113261912113206) (lf 434227) (lf 434227)) (node (lf 9076798002144061571222) (lf 8855446071655795523656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 118756383326216) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570207763) (lf 981891932828155950) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 7527082315773431414812) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 12818939916) (lf 1843297) (lf 1843297)) (node (lf 17249018049) (lf 6567788569145960087572) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361549) (lf 1008919579315667022) (lf 10537361549) (lf 10537361549)) (node (lf 110514274869385) (lf 900825483422728236) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 122607492628530) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309875) (lf 8707836071577133973542) (lf 3309875) (lf 3309875)))) (node (node (node (lf 106501) (lf 3244397) (lf 134153975529546) (lf 106501)) (node (lf 7315234829) (lf 8855446040869469945872) (lf 7315234829) (lf 7315234829)) (node (lf 120410953375891) (lf 8855446060660679245876) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 7231754255613330292744) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017446539126980612) (lf 13691805772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691405335) (lf 117660629778496) (lf 3691405335) (lf 3691405335)) (node (lf 12691900407449987498056) (lf 8855446074954330406990) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056379) (lf 7231790286609372577804) (lf 2056379) (lf 2056379))) (node (node (lf 10182836931262867980292) (lf 107214598209590) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1613893) (lf 7527172387765978988572) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 882810540257738772) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 7305793440084505690132) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 1080987068958376032) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 1117002666804314156) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 107758515617860) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 134151828045866) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 852060) (lf 4765048839)) (node (lf 1581231) (lf 12214255660) (lf 1581231) (lf 1581231)) (node (lf 46734814781461) (lf 9150666026733141884986) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662517) (lf 9002677715489687502856) (lf 16443662517) (lf 16443662517))) (node (node (lf 3154255887) (lf 864780749122306076) (lf 3154255887) (lf 3154255887)) (node (lf 8120623157) (lf 123158993305676) (lf 8120623157) (lf 8120623157)) (node (lf 104576584825608357357895706) (lf 1004393985495842824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 97865930522636) (lf 1056863) (lf 1056863))) (node (node (lf 12282159251) (lf 1008908582051905594) (lf 12282159251) (lf 12282159251)) (node (lf 47834058006599) (lf 1008892084881096732) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 1004400584578973734) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 115458653700116) (lf 3326229) (lf 3326229))) (node (node (lf 4362346513) (lf 7084252365015470014480) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 7527082325669036064814) (lf 1679437) (lf 1679437)) (node (lf 16175177963) (lf 122608834805830) (lf 16175177963) (lf 16175177963)) (node (lf 3342667) (lf 129754318340146) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188989885118226436) (lf 810737552788455440) (lf 1098997064119681112) (lf 1188989885118226436)) (node (lf 11289920813158069854226) (lf 11677630510) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 65426781003847) (lf 8265123235300205346880) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 882780300735184904) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 105564055535660) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 131956025983066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 1062954524547579912) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 118756651761676) (lf 2023615) (lf 2023615))) (node (node (lf 14698127515) (lf 1080973874818842696) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 900818886352863276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 14966669354) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 1062930883168501780) (lf 3162407) (lf 3162407))) (node (node (lf 160535408967684) (lf 1116971880478507024) (lf 160535408967684) (lf 160535408967684)) (node (lf 112713499443340) (lf 9150593962542034059310) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943791) (lf 14093639762) (lf 16040943791) (lf 16040943791)) (node (lf 3277145) (lf 129755526299716) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 9002956971651933814852) (lf 155653)) (node (lf 1324114369164140550) (lf 7379508356586416799760) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1695823) (lf 7600896326860307644468) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 778332) (lf 1974385) (lf 1974385))) (node (node (lf 13490069641) (lf 918823943845543952) (lf 13490069641) (lf 13490069641)) (node (lf 133603213615283) (lf 105565196386356) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415315) (lf 918844280784126024) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 7969885227341442498568) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971768328) (lf 10939433004) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1532085) (lf 864776894657429532) (lf 1532085) (lf 1532085)) (node (lf 12839366271999406604316) (lf 860280996711710732) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658034785) (lf 945832893736435724) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 981896879892283468) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 1008905279020367916) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1098983323848310826) (lf 7986798631) (lf 7986798631)) (node (lf 3309867) (lf 7969876236634862157862) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3228003) (lf 9002956972751445442630) (lf 1335435)) (node (lf 10994736881380184383498) (lf 9150485859658302554128) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 50033618231379) (lf 8043699249423435006004) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896979) (lf 1098993770618060882) (lf 7986896979) (lf 7986896979))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 434197) (lf 105565599039546) (lf 434197) (lf 434197)) (node (lf 48934106603593) (lf 981896874993287244) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905708437720) (lf 945830694713180168) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013707411) (lf 864790095440904244) (lf 12013707411) (lf 12013707411)) (node (lf 1581217) (lf 8855247889082935050268) (lf 1581217) (lf 1581217)) (node (lf 12987084341976450662432) (lf 972882532268441612) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3187075) (lf 6567806583544469602324) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 119859854393428) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 110514207752328) (lf 981890277923356716) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282196226605860044872) (lf 891820491177246788) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359035) (lf 7969876238833885413418) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 1062960569982451786) (lf 9463472261)) (node (lf 11142328850567594819598) (lf 98966515908636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 9150485880549023481910) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 630578721601978376) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 14631329882) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633159703) (lf 112163608428616) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570696) (lf 1080987063388209236) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846119099) (lf 666609717644263436) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981059645553156100) (lf 1116992774085738550) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97926681115943859833552900) (lf 9150485866255372320796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 12819005460) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 882786897804951572) (lf 3244301) (lf 3244301))) (node (node (lf 1564827) (lf 98965710602256) (lf 1564827) (lf 1564827)) (node (lf 129207314784459) (lf 1008918473160097836) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444023324234301610) (lf 1098986074036666436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 1062942977796309034) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 134156257230956) (lf 11208351879)) (node (lf 1581201) (lf 688172) (lf 1581201) (lf 1581201)) (node (lf 64327403610181) (lf 918839882737614912) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027414004498612) (lf 765686710423339016) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301723143) (lf 89620667334684) (lf 5301723143) (lf 5301723143)) (node (lf 171531867521076) (lf 119860592590926) (lf 171531867521076) (lf 171531867521076)) (node (lf 999919527894007962) (lf 891817738707189768) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105595) (lf 882782498953134092) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 918839888039215168) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821732469624815622) (lf 8265123215508996046876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 860261) (lf 14966636582) (lf 860261) (lf 860261)) (node (lf 3522845) (lf 134150351650836) (lf 3522845) (lf 3522845))) (node (node (lf 12953329809) (lf 8855139796094808195088) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688525) (lf 819750795330633774) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080994218402152652) (lf 13557555274) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3490127) (lf 7453376426261984362564) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155659) (lf 3293533) (lf 9002983993249698086980) (lf 155659)) (node (lf 12282290311) (lf 8043591143241168617488) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339945998) (lf 7527136372163099492404) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 852063) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033271307) (lf 107212048072720) (lf 5033271307) (lf 5033271307)) (node (lf 133603213598867) (lf 117659824472116) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415255) (lf 963880277192114248) (lf 135804250415255) (lf 135804250415255)) (node (lf 8658034805) (lf 111059801817096) (lf 8658034805) (lf 8658034805))) (node (node (lf 88520417976457) (lf 123156241842220) (lf 88520417976457) (lf 88520417976457)) (node (lf 1581213) (lf 1008892084880769052) (lf 1581213) (lf 1581213)) (node (lf 778331) (lf 1004400582834143244) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 8707836057283482812428) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 1080976073842098252) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259986953) (lf 918834384642424876) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1004411580500721714) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 111061815083046) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 1062958370959196230) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 8043708236831480463376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227757748243) (lf 8043708256622689763380) (lf 63227757748243) (lf 63227757748243)) (node (lf 7718199347) (lf 12818645084) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559941) (lf 13087719478) (lf 15944059559941) (lf 15944059559941)) (node (lf 12148170901) (lf 123157785346106) (lf 12148170901) (lf 12148170901)) (node (lf 66526426882121) (lf 8855446073854818779212) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255332443) (lf 8707836055084459556872) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013756563) (lf 1008905283517022260) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 8264979100320919928860) (lf 581699) (lf 581699)) (node (lf 1153045214564909216) (lf 105012756545548) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3285391) (lf 7231925398996240449556) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 981902379597906006) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 918844280247222316) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 13154115652) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 111062083518506) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3506545) (lf 14093713490) (lf 13221601413)) (node (lf 11745419407) (lf 112160655638556) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369477) (lf 8265042167208377647162) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724918087124272316468) (lf 7453151213295266594824) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 702640716170477700) (lf 16107462768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968320663) (lf 123158724870216) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454570696) (lf 9150666047623862812768) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248985325) (lf 7969741114352389636108) (lf 17248985325) (lf 17248985325))) (node (node (lf 85771907383428) (lf 927843788759089210) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311429) (lf 8265060165114212745244) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892547) (lf 972882532805312532) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 7748524305053594992660) (lf 3408145) (lf 3408145))) (node (node (lf 1826967) (lf 112159850332176) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 981897974504865836) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722466349) (lf 13289119814) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293511) (lf 8707746006181656166450) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 115455700992082) (lf 13356032135)) (node (lf 131954281660560) (lf 16107044908) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 8043708263219759530048) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896983) (lf 8707664918298619166728) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892722831) (lf 1008895937198424092) (lf 13892722831) (lf 13892722831)) (node (lf 11585104751532957843482) (lf 15033172052) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555817045) (lf 9127583752) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 7748524300655548481548) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 981890282822516800) (lf 6107144219) (lf 6107144219)) (node (lf 113812943986823) (lf 9150666010240467468316) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852564549) (lf 1062972118746890278) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 9002956945263654748180) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 819734300642869264) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 7527172397661583638574) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 122609103241290) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 111063828348996) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 9003074065242245660740) (lf 1204357)) (node (lf 1360008) (lf 837748701165731856) (lf 1360008) (lf 1360008)) (node (lf 131405532717199) (lf 8043645206227906461748) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200706664) (lf 15838576735) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10403029131) (lf 1008895936393117712) (lf 10403029131) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 105565330604086) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 9150548940839411433544) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034793) (lf 909801898499457032) (lf 8658034793) (lf 8658034793))) (node (node (lf 720655664502898824) (lf 927848737299611694) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516155) (lf 6862999529118679597084) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 1004411577950584844) (lf 1827035) (lf 1827035)) (node (lf 2105537) (lf 1098955282677727244) (lf 2105537) (lf 2105537))) (node (node (lf 10478164982626875817996) (lf 981897979403911246) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57730333745161) (lf 1116992771199516716) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 945860937054306354) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522863) (lf 11140923430) (lf 3522863) (lf 3522863)))) (node (node (node (lf 73733) (lf 3342697) (lf 13556744266) (lf 73733)) (node (lf 3020251149) (lf 1116971880478834704) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020455122562727954) (lf 1008905279020630068) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 134153237332072) (lf 16443662547) (lf 16443662547))) (node (node (lf 42334217805837) (lf 13087801408) (lf 42334217805837) (lf 42334217805837)) (node (lf 134152566751380) (lf 112163071557696) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769417) (lf 1008919572671791182) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056435) (lf 1098953083654569992) (lf 2056435) (lf 2056435))) (node (node (lf 1220629) (lf 918841538581725238) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 8043645193033766928412) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1004393986301149204) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 7969795161945964691476) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385855918146) (lf 981894675969933356) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846266603) (lf 972885284470063172) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 11409260586) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 3195253) (lf 14496366680) (lf 1543577607)) (node (lf 131403384971431) (lf 136349911810076) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 1008908577555513402) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724918087123332661300) (lf 666607517815701512) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 918820095354028164) (lf 89620667007004) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1107989974220062870) (lf 13690896460) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 67626206978123) (lf 1004379691844468744) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754267570412) (lf 93467883945996) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 98966516703364) (lf 963877535123947578) (lf 98966516703364) (lf 98966516703364)) (node (lf 1026930679425286276) (lf 8265069172313467502620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925283) (lf 81370840555540) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 8707754996888236507156) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 131951059927056) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 136347495596076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749316948012) (lf 1004418178912763974) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3195211) (lf 118759201898546) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205138888510980100) (lf 13087408144) (lf 118754235875416) (lf 9740205138888510980100)) (node (lf 63225878437907) (lf 105564793733166) (lf 63225878437907) (lf 63225878437907)) (node (lf 48934106587207) (lf 1008911876090396736) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 7748515291257270468616) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 98966985670700) (lf 13892706439) (lf 13892706439)) (node (lf 12550758555) (lf 123159664394326) (lf 12550758555) (lf 12550758555)) (node (lf 51133398294557) (lf 105012488011784) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 111060070252556) (lf 2056383) (lf 2056383))) (node (node (lf 10537361555) (lf 927851485340483656) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 927837185984806956) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 909832139498405930) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 9002983966861419020308) (lf 3260709) (lf 3260709))) (node (node (lf 160532187676676) (lf 927820693310373904) (lf 160532187676676) (lf 160532187676676)) (node (lf 130305886871693) (lf 8043708253324154880046) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 1098989372571549770) (lf 16175194343) (lf 16175194343)) (node (lf 3424599) (lf 118760409858116) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 13288308806) (lf 1204359)) (node (lf 58827831894059) (lf 8855301925681393827856) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998050958) (lf 8043681235024925491252) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 16376389748) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 7852171315) (lf 12214501430) (lf 7852171315) (lf 7852171315)) (node (lf 9076798002144061472918) (lf 9150593976835685220424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 9127559176) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570256915) (lf 1008913530592428078) (lf 5570256915) (lf 5570256915)) (node (lf 1564855) (lf 7600869292068403839004) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695256) (lf 9396019212) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17248952545) (lf 7231871355800711905300) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223348365) (lf 1080977171206242382) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502125705) (lf 918839882200645676) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642313) (lf 105015306682418) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326259) (lf 9002983976757023670310) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630618117) (lf 3260781) (lf 945866978596896842) (lf 4630618117)) (node (lf 1351139264859291660) (lf 9150593946049359642640) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 133605092909203) (lf 7527109351664846848054) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 7305541231908302716936) (lf 16846315731) (lf 16846315731))) (node (node (lf 81000834017453136196747268) (lf 13826023502) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3691307031) (lf 119859653066816) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509769) (lf 981902372551442516) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315739) (lf 7305577262904345001996) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046450943836164) (lf 963870386754863158) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 46734412161093) (lf 7600959364060951412764) (lf 46734412161093) (lf 46734412161093)) (node (lf 13060808272824844976194) (lf 882786897200971796) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 1117015865977405536) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 927853678659469356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 122608700588100) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 972870984175124522) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 15838576732) (lf 9597689991)) (node (lf 1433745) (lf 12885426220) (lf 1433745) (lf 1433745)) (node (lf 64327135158293) (lf 900825484228100160) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114405) (lf 91268592222216) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301739535) (lf 900809546141335580) (lf 5301739535) (lf 5301739535)) (node (lf 8120705079) (lf 131955086458956) (lf 8120705079) (lf 8120705079)) (node (lf 138003407855819) (lf 860280996443275272) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 7969795157547918180364) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 1080966176089964602) (lf 14429642899) (lf 14429642899)) (node (lf 47834057990151) (lf 1080949679992766492) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 1004410480183771174) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 118757188632596) (lf 3375389) (lf 3375389))) (node (node (lf 6509830161) (lf 7379400270195359711248) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 7600869301964008489006) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726093) (lf 108864469794886) (lf 15906726093) (lf 15906726093)) (node (lf 3359055) (lf 134152364916786) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9731907719) (lf 878301992559493136) (lf 9003074076237361938520) (lf 9731907719)) (node (lf 102816619602099) (lf 123156980039726) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 8855419045659984740416) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 8707745983091911983112) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143082815497) (lf 109962102112300) (lf 18143082815497) (lf 18143082815497)) (node (lf 12953542837) (lf 136354072559706) (lf 12953542837) (lf 12953542837)) (node (lf 53332555702301) (lf 1098983321566609416) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958111) (lf 9395994636) (lf 1958111) (lf 1958111))) (node (node (lf 12550627475) (lf 927853684363739212) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 918833285130780716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 105014769713194) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 9003074038853966594068) (lf 3211559) (lf 3211559))) (node (node (lf 1315106070263595012) (lf 6641611572038928285712) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1062962225558880396) (lf 9150666020136072118318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 14966997074) (lf 16040911055) (lf 16040911055)) (node (lf 3293529) (lf 134153572876356) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 548869) (lf 3178845) (lf 972885277826285636) (lf 548869)) (node (lf 12282355879) (lf 7527082309176361648144) (lf 12282355879) (lf 12282355879)) (node (lf 61028197556295) (lf 8043618184630142189620) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 1826908) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900799099506311300) (lf 918841536031588368) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816619585683) (lf 109963242962996) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 8265060189303468556360) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393833) (lf 891787499184635912) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79724190736521) (lf 13086916652) (lf 79724190736521) (lf 79724190736521)) (node (lf 1532061) (lf 900805692213264412) (lf 1532061) (lf 1532061)) (node (lf 12839352759550854397980) (lf 765688908842614796) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8658034753) (lf 945832894541742092) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286173) (lf 981896882039767116) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1080962874132037676) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 882810542271004722) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 9002893904764476096550) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3260771) (lf 972886377337913414) (lf 1597579)) (node (lf 102816082649227) (lf 918813494458548240) (lf 102816082649227) (lf 102816082649227)) (node (lf 47834460741651) (lf 8265060178308352278580) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986896947) (lf 1099000918718709842) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (node (lf 958517) (lf 109963645616186) (lf 958517) (lf 958517)) (node (lf 66526426882133) (lf 1008918473160163404) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200477912) (lf 8707809033486695284744) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14161191059) (lf 918833290969448500) (lf 14161191059) (lf 14161191059)) (node (lf 2105537) (lf 819740899725983772) (lf 2105537) (lf 2105537)) (node (lf 140752589668568) (lf 1004421473555382284) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195139) (lf 7231889370199221420052) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 123156241842260) (lf 270363) (lf 270363)) (node (lf 972888033719779464) (lf 1008911876090232876) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196226605860028488) (lf 1004411581708681284) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391803) (lf 8707746001783609655338) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 1098989367538286666) (lf 10000343173)) (node (lf 11745452199) (lf 100066027552796) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970752647314) (lf 864793388674187322) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159701) (lf 6567707497755597504520) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 112709673787525) (lf 15033720928) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 113263120072776) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 8265123247394833252438) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846332141) (lf 8707529812508821061644) (lf 16846332141) (lf 16846332141))) (node (node (lf 99516339626131) (lf 864793393975787578) (lf 99516339626131) (lf 99516339626131)) (node (lf 125907840344261) (lf 918820091528314908) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 9932890132) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 8707745989688981749780) (lf 3293453) (lf 3293453))) (node (node (lf 1826971) (lf 100065222246416) (lf 1826971) (lf 1826971)) (node (lf 120410282221707) (lf 1080976068271767596) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941613) (lf 1099000917779185732) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 1098971775352143914) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 972892974407680082) (lf 13355835527)) (node (lf 1974465) (lf 14362001452) (lf 1974465) (lf 1974465)) (node (lf 48933972254741) (lf 8043699256020504772672) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 8707628889501600137224) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 107212853379100) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 136353267253326) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868826) (lf 1004411577682149384) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105591) (lf 882782499758440460) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 918841539252813888) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 9150566931048665137180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 1004418176765280294) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 7969939277134040809492) (lf 3359007) (lf 3359007))) (node (node (lf 15100813457) (lf 9150287701274697891856) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710733) (lf 7600896323561772761134) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 13556768842) (lf 1957999) (lf 1957999)) (node (lf 3539279) (lf 108864805060676) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 9518817189505810874372) (lf 3342685) (lf 1098986069003305028) (lf 9518817189505810874372)) (node (lf 15503646887) (lf 8264952072126085890064) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339913230) (lf 7600923348458071916596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 1826920) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2885902347) (lf 963877532305375248) (lf 2885902347) (lf 2885902347)) (node (lf 6863008549520194945170) (lf 123157382692916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 1008916274136907848) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 7748542312855034740744) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731940489) (lf 131952334995500) (lf 9731940489) (lf 9731940489)) (node (lf 1482909) (lf 6641611578635998052380) (lf 1482909) (lf 1482909)) (node (lf 778327) (lf 882810539720867852) (lf 778327) (lf 778327)) (node (lf 2105593) (lf 9002983962463372509196) (lf 2105593) (lf 2105593))) (node (node (lf 10477894764999764770828) (lf 113260637093966) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57730333745221) (lf 927841584031383596) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 909832140035276850) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 115459861659686) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1098987168515031110) (lf 1089541)) (node (lf 1053937981793255562) (lf 8265069165716397735952) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222141603906) (lf 8265069185507607035956) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111830139851395719213236274) (lf 129755190755420) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 24740957921293) (lf 12483584058) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154611) (lf 131953878499386) (lf 16443154611) (lf 16443154611)) (node (lf 53332287332425) (lf 9150593979034708475980) (lf 53332287332425) (lf 53332287332425)) (node (lf 8255332411) (lf 9002983960264349253640) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 1080962877555081268) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 7379562406379015110684) (lf 614467) (lf 614467)) (node (lf 843877) (lf 122604942589964) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 7305712375291212873748) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 1008923977362178134) (lf 221199) (lf 221199)) (node (lf 50033081294923) (lf 927851479636181036) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266891) (lf 14966882372) (lf 8255266891) (lf 8255266891)) (node (lf 3408193) (lf 909820589391822890) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 129756465823826) (lf 13221666949)) (node (lf 16040452263) (lf 10469670940) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610195) (lf 9150485882748046737466) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724918087124272185396) (lf 81372987424776) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7526974222789667537028) (lf 16107724912) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 855784546461073558) (lf 131954818023496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136354476007624) (lf 122606687084582) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105589) (lf 6567806579146423091212) (lf 2105589) (lf 2105589))) (node (node (lf 98966516703378) (lf 927848738104918074) (lf 98966516703378) (lf 98966516703378)) (node (lf 1026932878649893058) (lf 9150503880653881835548) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892515) (lf 105013293318164) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 7969885233938512265236) (lf 3457297) (lf 3457297))) (node (node (lf 1564815) (lf 9664364560) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 1008919572671741996) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429734148749317144652) (lf 13288333382) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3342663) (lf 108863597101106) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 1062964968028864594) (lf 7305658333200028598407)) (node (lf 1466419) (lf 16643981356) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 8265069192104676802624) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 9002812823478508863496) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 1080953531236483100) (lf 11745222795) (lf 11745222795)) (node (lf 12550824107) (lf 16107044948) (lf 12550824107) (lf 12550824107)) (node (lf 53332555817037) (lf 14966390792) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056439) (lf 7969885229540465754124) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 1008911880586788928) (lf 3959644179) (lf 3959644179)) (node (lf 127008023060679) (lf 819750793317302316) (lf 127008023060679) (lf 127008023060679)) (node (lf 958565) (lf 1099000915765919782) (lf 958565) (lf 958565)) (node (lf 3178789) (lf 972858889547218964) (lf 3178789) (lf 3178789))) (node (node (lf 1400995) (lf 864770297587662864) (lf 1400995) (lf 1400995)) (node (lf 59929625468941) (lf 900815588623450158) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 111063493050442) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 7748542345840383574084) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 111063962566726) (lf 1335429)) (node (lf 1400875) (lf 9150422809263519252496) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 8265006135112823734324) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194349) (lf 15839518828) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476770955) (lf 1008913528579162128) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 109963377180726) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 8265123239698251857992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121032793) (lf 8707773004689676255240) (lf 8121032793) (lf 8121032793))) (node (node (lf 1204243) (lf 107214061338670) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 7084360458003596869660) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 909832137485139980) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 1062926485121990668) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 981897981551394894) (lf 86322065875085) (lf 86322065875085)) (node (lf 12101532535098123534344) (lf 864793387331960876) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129454243913) (lf 1004418177570586674) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162419) (lf 129753513033766) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3178861) (lf 13556842570) (lf 4630585349)) (node (lf 7315234859) (lf 8265123208911926280208) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020456222074355730) (lf 1080962874132299828) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 1099008064269221996) (lf 16443662515) (lf 16443662515))) (node (node (lf 80999653353768227677749252) (lf 13423370312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 113262583201856) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584173128) (lf 8265123242996786741326) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056427) (lf 9003074032256896827400) (lf 2056427) (lf 2056427))) (node (node (lf 29139004465171) (lf 927848737836482614) (lf 29139004465171) (lf 29139004465171)) (node (lf 1663171) (lf 8265006121918684200988) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 860280997248581652) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 801722104512135188) (lf 3482023) (lf 3482023))) (node (node (lf 1319067) (lf 1080983770423492698) (lf 1319067) (lf 1319067)) (node (lf 99739700883462732043010058) (lf 1008916274136809516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726091) (lf 1004421477313478724) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 11409358890) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 129756868477016) (lf 2617319431)) (node (lf 131403384971407) (lf 11677319212) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 1116994970223018042) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114419) (lf 666607518621007880) (lf 16712114419) (lf 16712114419))) (node (node (lf 918820095555379332) (lf 810737553593761820) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 860268901815189512) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056891) (lf 7969759128750899150860) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 981886984287633466) (lf 1237015) (lf 1237015)) (node (lf 1026932878448541828) (lf 963856087936303132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 1062954525352886292) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 111060607123476) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 136349106503696) (lf 4362346525) (lf 4362346525)) (node (lf 8634058123378647646346) (lf 1117015860944044076) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429720636300764741676) (lf 1004421477447696454) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3244363) (lf 11946131506) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989884648439812) (lf 734172510832263184) (lf 1098997064119582808) (lf 1188989884648439812)) (node (lf 11289668611578937106450) (lf 109962840309806) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 65426915254343) (lf 8265105220901695832128) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130743) (lf 7969876220142187741192) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 102265520603180) (lf 13892968591) (lf 13892968591)) (node (lf 16845856939) (lf 136353804124246) (lf 16845856939) (lf 16845856939)) (node (lf 51133398229021) (lf 105012488110088) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023663) (lf 7969903243938975268876) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 963880284506996808) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 819754091852234796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 12819185706) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 81370840530964) (lf 3309861) (lf 3309861))) (node (node (lf 160535408967724) (lf 79170474704912) (lf 160535408967724) (lf 160535408967724)) (node (lf 130305886822541) (lf 981880382318870574) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 14093533247) (lf 16175194319) (lf 16175194319)) (node (lf 3178841) (lf 13154091076) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 13288407110) (lf 1335431)) (node (lf 10994520702001000833034) (lf 7527172381168909221904) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1071978770998018190) (lf 8265042163909842763828) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255348851) (lf 1004421478253002834) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476885643) (lf 1335340) (lf 11476885643) (lf 11476885643)) (node (lf 3557187605) (lf 123157516910646) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 9150666034429723279432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 9127657480) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570453523) (lf 1080971124630487086) (lf 5570453523) (lf 5570453523)) (node (lf 1564847) (lf 810733700471226396) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517664) (lf 14966423564) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17248952513) (lf 91269397528596) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805813397) (lf 1080977173353726030) (lf 10805813397) (lf 10805813397)) (node (lf 119310502109321) (lf 927847081589604396) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860044900) (lf 97863514972210) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178809) (lf 97867943788586) (lf 3178809) (lf 3178809)))) (node (node (node (lf 172037) (lf 3309933) (lf 945866979402203210) (lf 172037)) (node (lf 1433647) (lf 9150666003643397701648) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 837769591886659638) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 76974940848136) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720907) (lf 1597524) (lf 86321394720907) (lf 86321394720907)) (node (lf 7986405415) (lf 123158187999296) (lf 7986405415) (lf 7986405415)) (node (lf 136904298930391) (lf 1008926169741606996) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315707) (lf 81373255860236) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645553156114) (lf 981891933365026870) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 97926681115943860034904130) (lf 900805693018800156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 891817739512496148) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 7748515297854340235284) (lf 3227913) (lf 3227913))) (node (node (lf 1826977) (lf 1117024662070427760) (lf 1826977) (lf 1826977)) (node (lf 120410416455883) (lf 112155823800364) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 107764958167108) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 972870984980430890) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 16375513180) (lf 10134560903)) (node (lf 1974447) (lf 13422362668) (lf 1974447) (lf 1974447)) (node (lf 51133264076869) (lf 8265042170506912530496) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712114357) (lf 7305676339897124077576) (lf 16712114357) (lf 16712114357))) (node (node (lf 3154239499) (lf 918823944650850332) (lf 3154239499) (lf 3154239499)) (node (lf 8120705077) (lf 136353133035596) (lf 8120705077) (lf 8120705077)) (node (lf 120410684874907) (lf 860285394489851912) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 7305793435686459179020) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 1080971125435793466) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768226848834) (lf 1116978477548601372) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 1004413778718703654) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 9932865556) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 7600761199080276983824) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 8043591159733843034158) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177957) (lf 1062972120894373958) (lf 16175177957) (lf 16175177957)) (node (lf 3408207) (lf 8707836078174203740210) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13490004103) (lf 837759150552727568) (lf 134148204068956) (lf 13490004103)) (node (lf 100617462112403) (lf 131953073193006) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215151126) (lf 8855446067257749012544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 9002893888271801679880) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224988445433233416) (lf 109964249595948) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953542813) (lf 131956428636256) (lf 12953542813) (lf 12953542813)) (node (lf 51132995575837) (lf 860268902083624972) (lf 51132995575837) (lf 51132995575837)) (node (lf 1958079) (lf 9396092940) (lf 1958079) (lf 1958079))) (node (node (lf 14698111123) (lf 927853686511222860) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 927840484519739436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986815079) (lf 105014769811498) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 97867675353126) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 7379481334988652527632) (lf 1368103) (lf 1368103)) (node (lf 129756131049612) (lf 7084369478396991160372) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040911023) (lf 14497079384) (lf 16040911023) (lf 16040911023)) (node (lf 3359067) (lf 7969939303522319876164) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p33669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa460f88290852b07c414a423383de08ca1bfc33506fd0dee19a837a86ef0cd41bb4379866a0de21eac33707a90f5e19b83d6888f0ce422344978a2e125a24cc51709311ce62fb873889d7145427544e78a2a139a272c51509c913a628a84e88a53144c29445278a26149a295c5130a5545de19a91a0a2df0ce48bb511183de45ba86cc51721b1438e0f891109f0f0c748714f23809e42a2790cf211e463e742338f86a35701940e851a98492026c11751a78eb221622c7c58f0d4146962ed85df0ab5468e0c08154a34301b42c8837ea33f07c435d86b5052d03ce07980ef00590d0e1958342a33b142c3868520a337463c30d4f859f0a113c23484651e7d3e167c2845d08b23d027c2cf6708e23ffa222c33908893c868cd8f8508e23c828cdc46908ca3c728ccc4fb2301465e0eb816b0325465622e900083531c142879193084a1ffc400886b10ce204c3f99159035211fa3b2c1d9103e064c3db8764a303077c8c0519382e61acc21284d88a4b142c292435580920d528c8c4b1094e2bd28c7c5f50be6156a42fc86110bd463628581d909f614828c5c247045946267a4900d08a240128c3cf79201e116c83851858dce1bbc36a4ea5865601040a08ea5068511163208444a307145c33e836f093911160988444a303142c386852122320c8a8bfc3370b86156a8bec04b21a91e1e3d58786a2f7049c22351798a2e144c26451778a2a145c22051758b1e162c38051738672049c22251158e2244528b8c339088943062c080590b461e3e03b874190661cd640887408c4f43043c7458581b60912161c5850c4e0b0c29e82050e6a20aa8b7c5c3014608c28b6c5630b45087e045821ea2d717fc2fd855aa053022c1124b3b943e2cec0578bac9fd340a4804838d1fd140a61c98387205145a61c9856306852a0e8498a9315060b7454251678dde1b943535165863618cc31b82faa2c700f48b0c56906891f0640887c0a2bf046c01f82ab08ba436c758c75702811d6640887589d4b1f0c3adc7ab0eb539e67528eb108b239e28aed15d08de115c754515d9d4a1174758515b8272064a8acc4b10a411c86390852aa2af17bc18b80db0485455628587090a45454e2b585ad011643cc11191518f061dba8a7d12d0e1e1c028a6c3350a32145c1bf452d8e4214b28a5c259013a03dc1ea51498122088a3cbc8630f2d14b628981e90a59451e0768114a28b45147fd856d20c945162b385691ff9450e32b855a889304c422451418e7a1eea89fc4a315a944f601b8340a2770cd403380f706fd0a2e016909b05160b4a842d0851fe944e604c83d2a26f145c84e802d02ea074289ac7ad226721ac3c741918a16148c0c89131902a1d7e433875ea25f43043ee512d8d6e1ad42ad40d78b76180a069c0d30026035a895c09907a944a68938ffb22463fb2893d12707c20f7c7805127a0720fb477a5125835e0402891c3e707be3b8220ec51901ee1072890c09907ad447e7398ea107da38fa88ed11d1ff60fac780511d87d20fbc770511b9dfa41741f68ff6a2331ecc40dc81d1035445e359817305d544562f98700a227013c1a951118c8204c4149510f8c62156c3398664a1ef14f487b85d6a21b0a8c23881190285442e2b281faa213161c02d8364a20f07e4882c07522071dc439ec8650e794406092814b8096068c0a546a98ede1ee441681fb068619242d146a58d521b9c35250ff8e221b5287ec83b0ee543ee1f785d6a1f31c943dc50f7906e218c41050f588de194a879c03b047607f2878c5ab0ba543be022810f01a143b60c38142a1d716b411c85d2a1d30bd40e8483b90ba20ea873c1a1021a0332398c7c10e6243963bb81f88e5b1cb442b8652a1c71a040b182d28fa71f4c43187b8a1c300f411a857103f1437e2b6804108e20d1286ec45d0236050a86dc56f055607f286cc68102c6126a3b3c1d9036a14843b3886b10251d5e3ba88430ead435e026835282ab1ae4273414f82aa00540a750d5812e0332867c5130a59176619b90ce8bab176429885d4a1a742e40a550d18b560f8c2eb50cf8b86028c1ea50cd8a6a1682865c0052189432604b8247045d42e6091812103a11dee2c190bd0b4642e43bd441d8c021072863c5190c0210821a8c33306a142360f882b121194316311827a8f03146420e47358e6a1e023e6c8110f99430e371861310d243064358844a17f218c3e947c58d22168a1abc33306ad1c9639287c4a17b000485dc583040542e6431882ca1530ccc854478390c61e0a85bc7c70fa942be2d690ae8fdb1cb43f650b58b020d8a417c5a30e531ca441750b38b4614dc32547c78e521f1a858c33306a91df63be88650f3142be41b85d6a15b1f4c4318836a15721943be50a98aee0d5a853c12502a54296431877aa147160c2d150a1824e054a84fc8190e9f212c3a7509d82ba0584016509b82be056c01650998d7205ec273509781b6040a39cc515077e1072191c31306451cde2f787090a1a036c0ee85231026206439c87370ffe1d3c42484db02020f9c308509580fa02040165093a126425416d8a94a12b2b0c849c2df05b22a8a129c1ed04a608aa848c4b109462bda847c3e91d394236092863705253a161c28393071e3a12845c06500d20742841c04d21054226226845f1ed1421e01a803f007638e2842c3ed07d23c22841c3f306ad) (ReplayFast.packedGroup 6 0x1ae48f0527786da106a93ac5b904ba08ba939c04702a149c68998240a4df15042a88664a4db1adc118526ba13e48ca934c801102948c60f19230a4cf0c8c0ca87630f65499606e8100a4c748441a152618bda03748a1525f8c761a0a0bac17502ee425292ec6270c21496e0ba8177005949662e68610a4af103c1c48612a4ab18d48b947698e9e1da23efc8010fbd494e4228610a4a31004927c5770cc948f62f780db0fce1f743a98795108a48f2926c5ef01b6204c40c91330e9e212491ed157247a040239bc1730d661cda925c5d70e931d2442052498fba1032923c6790e0149161d792438be21032920c63b0e0148fe2f88242a47b08e4308523b8b4648e63948770a46f1ecc40d8524a46b036c2f79142a467036c08052318e3a14aa917c5b9045948b62bb90b0a457076c05991caa453086417652278fea1202912c71323d5488e35c817b23c148860ef91c2a36746cc308521f8dee186a90ec5ef23f9486e1d6840ca43302bc9065217809a0d428fec70b23f9485638991daa42707ec908c7790f85483e84f8524a41b036c10c810122ae482e899874aa4131acc1d784daa40f426c16a520581ce103a901c6c509d505a60b48192a38f076405791a1238e20640d7874f020147062f691c0a4030374207838d0c2547fe06d91cb8646472c080428d8d7e05f414682faa3fb47444278610a3f71ffc3ae51f9830613a28fbc0a7047608d41ff91111f7147d611d8ed4a3e705cc35982ec9daf3b5c11d8fc0a3e30a1c1675125a24a06528f7c575069d47b68e58322a3d7078c29551e982f613a28f3c5ed081947962c8837ca3c7070c08a51e1877e13a28efc56b047643cc8eed0fd0bad476e0f3852aa38f07648e351d9878602928ebc3bf083947561df91d383061b14274461586d2106a307c6150db2183a8e8c1d7239f1c2c19151cd8432090a8e5c7510f6547263868322a38f46848e2d1310329470e38683232232148a8e0c0dd081946fe4248612a37b05ac0ca51bb813203528dcc1952262148a8dbc6b909d146d62f6835b081d213e3da884ea367464c292439786b60e5a8d8c5232327206c426518b8fba1d2a8c4c5f1048944f689e86128ec31d3c3b051698fda1efa8b1d1a1213e040a3c3c7870ed945864138812a2b3026c0518780a2a7017402f81d0a2971cbc3b55149836a20a28a1c1010c2244f63a9884ea23717dc20f51158bee186a886c3690939441e06e8102a1f704c432082948d5315b4354428b863a0a2a87ac57322851d9e2858766a1671584859473789de1cda0d4c669035143061c690c0832307640c850e7866e452a86dc035220d43267c29188a16b1c148ac50978ace43d2438c56721f521be88e911a90db14348c9486b87da458a434c03722d1219e35b911490cb07b48c54585862e1612390c5130e41218e195916090c308ec8a9485d865644f242bc5b12291214619690b4909700fc86d481d808a439a408c04122191f960f790c884870c5c12143bd865e0ef23dbc1db212d148e285852286bf0cb41af4365865a0d92122c31704890ee619783b884830c5c120434186560d0219fc32b067d0d16195834488670cc42194361865a0d821b1c32d06c50d9e1968366885f0cc42174437866210da218c3310861136e28684da881b144420647338f6e1cca3dac7b70f691e563db87948ea71edc3a941b5903a06d23b1c81d0ec51f4640e87e48ea320743a847ab903a1f42007c7ab001d1de63d587788e931eac3a447438f561d0a3cec7ab0f391cbe408872e901b204440647fd90221ff23a3c8110e8d1fbe40887ee9093212c42447e390961f8a3c6c84b0f191fd643087f49003219c40047a790ce1e9a3c5c8670f15209e43588268fff21ac3ff47dd90d61f723d2c86b0f49210e42188569017210c40547fb90861fea3d1c8430f45202642e88088faf21743eb474590ba1d123fcc8650ff11e8643287a09043218c410472390c61c8a3f4c8630fd11b8e43886e2905721b4371482990de1b8a413c8690dc518be428862e8a7b209c29e4825904a14f2411c8230a792086410853c8edb20ac29e476b905214f20dac76b03691da63b481b48e671db40da400f8e66003a397c72f001d1cae395800e8e4f1c9c00747238e46003a8d7c40307ad46b6027835685d30c5417442eb862a0baa176c31505d9136628684d888ff143c23f44818a1e1202205c5110815103e288840e876f0cbc1db43bb865e0eea1dac32f076910d619884348a43142c290451d8a16147228fc50b0a3d42262339088a35307bc8d451a38a2a468a8cec1df23390d56199835482ab14540aa517f83de45fa8bdc33922f546860ee9154a2730cdc89c44498c821122890c3372241437e19590dea1e715ac8795117862a445a895c337225544261969108a2270ccc88950d78666435a12cc31f04b1108628c8420845707bc115422f83de08ba116c1ef0459420e19b908286a70ccc1a944e38a2a138a1a7c333069d0f6619b83d887a70cdc1e943d1866e0f4220dc5190835106628c8418883f146420f42d1863a0b4216ac31d05a90b5e18e82d688830ce422042fb86360bea108c1ed042108c60f7823084a7026c129428f83e20a3a149c1f10525110e19c844286fb0cd41be449f8a2e127a24ec5170939126e28b849a859f0c7416742d3863a0b4a14bc1f1052d)) (q (ReplayFast.packedGroup 6 0x35d601a831b063235d470983ed1be2442c0fc8299053e08dc69b93351a0937c61c68dc980b236763bb8d8f8e6a01da6c2c31b0632442c8708299053e34c499a8d569aeb35d46c08df107c24cec6984d8186360c7c2e180a3046535d61f683df1aea025c0518d169aeb0c6c18f822a99e735849bb831b063a0c7c679853f0aba15042a185770aea0844029801b003a018411982971b1e4e4c1c08d751bc238d46d18e371b0a0cb42c080350b5a08dc0fc876f0e4a20841b2862d08e645c47124d7587020c6c18e8297063e08cc6ba8d8b1b3a35c46d0832d0b0200d42d6823703f21dbc392882106ca18846e44d759b9a382c196862307020c6c18f82330b024e543928821271e21446c084050b560f546ba53958ede00d4150910aa71f1604196938ea7273584679831f063a14fc108801106a14e469849096a71f1c9441088510b6216b420283d51be1363e67e8cfb19ca33dc66e8cdf0b5a0cb42c082370c460a84410876f03ed350e91c85a099e735846c78d4319e61bec9bb81cb0942127418e831f06ae004400a804f0092084466b8ce50a9645c4678847508a2328a9bdd37b15ad33ce6a18d6119e60d3c1cf8ceaa4771594152923a99e7084c679538d802a0d5a9bdcadf09562b6a6a1cd6126ee1bfc0e7831d063e107c6a183570022004c108854907a9350e6b09377271a11cc038831b063a0c7c1ab801100260054017804f009a08442a4854b0af608cc14b917126f6350c046832f1b9a01646a28e0b1bf235dc6c8811b001e15942d8862d0ed94e366c78d6126ee072c37a86ff039e071418e86fb063e0d5c0088013002a084420f85490a960f5456b849f09d2111a6c7cd8f1ac14e2e2b2923ba476442a57ecafd09de2c02396c72d0ee94e262b782a103f54e1e88181f8a70b144407381b4a7071f1c3935381938e0b744e4537f845635c29bec22d1ae14cae08c829f2655363e9bb831b0dfe073c18e831f06ae0d3c0088013002a00bc0278049009a08442a4854b0af608cc6c7841f07a94de63f787769b1f0c6c18e829726f6350c197808d1a8a33ac6e6838100b20c6c18e82971b1e1c943918365023604646e4c47322e236526c7c73b0ede01d405992fb03f20a7c2b28d9c9a87350c6e48d7519d2363c19682350116016414f811926f24bea9bdcd2d19fe344c6858d1719a63414196829f02320164048910b26f31cbc3bb5377863a0c7c9bac59100da08429b9c03f054a4caa9b8c549003608429b7c5b722414db61cd8354a6d715ac0fe90fd21a14da6043801b019d4d9e3bc81faa6cb174c42093638ef207da9b0c685099d4d7e046935d8eee1d1c05e435f8b020d7a9adc48326b3018c1be5357812216c41dd53558d1e11a432853538eea210c326535187ee0d5a9a7c30f16094d3618d831d269704c43208296a69301241a95347809a0d5a9a2c83b0ba14d0e0fa9341a65e02ea99fc3f706a54cf63ca86e2a6770c6c18f932ca6730c6c18f922ea66f188c08c933704f61e6c3ac8140a66f0b748d3c141234e194299ac1a306214cce31b8290a663022c05e532f8e8a1dca996c09704554cae0a0875722154ca61c68581264f01641b253258aee0d52991c03f2643050498fc75703f54c769888214a6370e142c0916ca633186c98bc31f063209b298ac48322e54c4e0938150a62315dc987c39f06a94c360238577073e42c2985c6512613210c3ba53078c4619428bdc63522f54c162f78610a6071c2c980c1db23953c9e021803f1e4d4bfe21e849ea5fb10941d784f32079490631f9240a5f700fc0fa52f98e3a476a921c0e724854a7e0ee80dd253e149297bc38f22d94bd601a856f054e4bce03b92f1a20607ea977c1830d8a139a976c0e901d600b2975c7130a551c860f48720a5d313bc973c3af20694b960f390cea5c71c3496f52e183ba499296fc1dd0a494b763bc876ca5b715c41a152d9a59a00b296bd09b005a09fc16952d58bda18428e2d1c50a414b465808acd095a2bd2965d2cb15e212bc56852cfa59e4b42969c163093d4b4656584ab15a14b3e25a84a915ed4b36097812b03a14b2e25a84b115914b2653284fb14814b1e0bd83c509d14b161038258a4f708bc2fc927aa393077c3d691c8a587180407b841ea3b303c48ec51f3843247ca960c19f21714afe0278150a5770bb495d8322a57b077c10c86b302e6472417692bb8f4e1eba95cc0970f194a0e94183408f1b16e411747898bde086411e87890f1a44cc3d882430356473a95bd13504854ad60ef91c8a567086411e87890f1a44cc3d882430db20c8a958c6370cc94abe0b684f522b54ab6359928ca4a7209c929512583aa1d443b19124a557427c08052618e12077493047698ed20402954c04501994a96952817f051d4a9e02b8204a54b438c148863f09cd4a8e0238086a543056c167529f881a4a763f18818a53721343085299824a0a3a94bc16309394a3610c9157251a0bb294ac3c7030213a292bc5ed0e961d443ee884d24ad4a4e1df9292a44f02bc8a147e1a44e1f82949c6e50dd24a4627481c30f014a3e3b187a8a51b1e9c3c8514b80ae160c8a5528b80960332944c26f05a54a1e0e184e8a50b05bc1754169844a015c3978784826f04dc0b4472b8fae1caa941c5a325031ca43dd527f808e454c016527d80920d4293dc5c30f0149e62c6837ca3c3) (q (ReplayFast.packedGroup 6 0x38de9a68471021e33c408d81409c6b015c0394e1986360c7415692989beb4d9c42d4def85ba29ca6f2c2711b0b07fc10a4d81a69a37e422c8e189ae7015c03b4cfba69a0c6c18e8dab008633ec8468def2532187414c910b0eea210c6fc8e1908b235c6348865099f733ec6a24d1784e207fc038821499f736ac021934d1a2e442c3ba884319f611c46fc8d618c42194a67dcd1b19f64cec6bb4cfb8086442c9a68df90eee1f043ac832b04e2160c18d831d0236116c0a1834510d2061c1ed8cfb052e005401180cf021e33aa67dc61d0c6e33ea68bc31b063a0a6415582910c6e386267dc32b0ede1ddc3f488210f8210d42d685b1068a134471b8df507b64dba67bc3f526dd337618f8319021e09b261ec23b03f121c62d688708b93134c1dd42719ac236141388043006a33ec9cd42719ac2361467b8c3d0b92382c2b2827107b6384c6c88d77274608d414c8d1b22160fdc10987771b5633ac3e08393068130f66b0831d063e30f40388061042215249c78cdc987b37941d68c3d19ba08ec11b8d1699bb37946c08d6126ee37346bb85ad1c6930f69be8d810b92382c1388d6126ee0fcc61e82371b5635cc66e8d711be24e8c14c910a987b4df4705856503f230f46d54de59ac24ddc6f28dcca1c343f42e94de59ac237942d58e35046e33dc6bb4e359ac217246c893a30532382c2c0832d0aca07dc3b7877710421cd430e8def1a8a084c01f8e348b9317246c2d37f1c1615946b0821303f21ddc39a8d851c6b33ac1c68d569b0b43846b045c99ac233dc2e48d1b046a35da2e4c5c91ac233dc13883f71c2608dc6bb4cfb84e235846c2939307ee0fcc9ca8cfa9b0b358467b82352669339634b85a28b9336ac2e4937f1c1615940fc8c3d9c16159413883db1ac24ddc3bb87c1187a0d022e4cd6104264dfc6d58d611c16159413883db26ee33941a08ceb0f861de46b08cf726fe382c2b293771c6a442c6b985c9046e36129c9cd610426334a9bfcd6104264df601a8ceaa6331bfc37693189a2f34146c08d16a6e316042d052f3817a1d2486847858f0a1d1c998512b8c6a45c26f0c1fb24220d026dfc11b06360c749a682970c6e38926d0d141068535fe15381fa99cb0e141c98ce499ef0c6c18e831f19e708b49b8822a84e333cc13885650ae236fa138c2711c1533a632f86a084e3358467982710b9233a467b832b008607ec3bb87710f821ca46bf886908d64ddc6d085811bb136861c9869122d935fe13885c9008607ec3b88729063a0c7c9cb8da100c2084429f85491afe18142f24da18c8a4ddc6728da10d5133de6b08cf319ee37840fd4cf79ac24ddc6798da50b021dc43948cf71aff1a442cf4cf78ee21ca46b0937719e636942c0831d063e181434885a3071a338c0308e33042133a66b08cf326ee35fc67b8d6119e633a41384e23823e1c8a6f0c035273533de6b08cf319ee09c42e49377008607ec3bb87c10686388c6f0912b056634fa895c46d1bb138ce29f85490bc9388e6b08cf304e2172402181fb0eee1cd46ab821319d537be18d831d024a0a5a6eed3050c4e16126d1c5b7225533de67b8da29ba71bb437d86a08d53010c35481fa9b471bb418e86fb06321a845414da18d2233f26c5c03f25e533de369827099d31b4c6e245c985320a9c14d85c88f8b004400e81508b934e8c3698da284e309c4153827126ee17246d28dbf0b02084c671838d006a07ec3b887290f89337e91c859e8b9309c42e490e119ee010c0fd86910d531dc4394931a8b9309c470593770b92362c021934d1ba6188422c872d03f517261c28cdf269a1724711804308b2191e93181fa8b93010c1c28581065607ec35487770ee21f04394834306824c6c2d086470b922082138d37706360c741388e0b1bba368414c8cdf19d2007403082970c6e37146f08cfd006e37c40fd4ce99b420a6466f8ce91bdd355e02c807699d30c6c18e831f0422152c14b8125269a0a649bb8d5719d2374c7198d3e9aaf388c6ab8e338086442c22d926299d30c7418f82110a920a64021910b1be24e3c9c98ce899bf4ddc6c38d8b0086337c8854da1a6ee0c6c18f8e3327424e8c6d0804326fe152466f81f9046e4df266fcdf10426337a9bfc04306360c7418f82110036018466f8df103f208dc9bf53a386360c7418f8291051e152c00e8210a7430c6c18e8dc52666361a719c31b063a362c9998de09bdf0c6c18e8dc51b0e18dc15782909bbb4ddc6bfcd7f1b4a0e349cd4d7fa6ee30f61c28393187909c61388dbf19ef38cc1098cf726ee37741c380431afe37bc1ef885d0f861de414d81fa9aff36046bf823726ee37741c3805900864e7e6ce81f89aeb022c05d42719aea09c49cdc21319c509c61388cfb842633ea138c27119d34e6c1098ce8a73b1ca42d0539b9b02010c9bb821319ca33741c2823703f21ddc3e0834107d233d2138c04306564e5c1d683df0b564e549c982710eda4e663bc81f8a72f4ddc18e831f0af61604108806119c94e5637a831b0dfe0c7418f938f0a921714108801b04554e4e1ef804326ee07f43bb87c106820e1461ec21319c909c618d831d04e609c461e538f86360c7c11b822d266b084c66e4d759aea43869bb8dcc9be300dc6f84d759b5638d41c68d7510b938d601a8581071a016418f83190f861eec3a1872900ea168407d860504d9) (ReplayFast.packedGroup 6 0x146423ec0a30b860f6223dc6370529101e23e847b0812101c8a453a1803603329cdc5130a2a2be42518aea81cb145428c83d307a2004c2a0835681c303840728722a54f144c28a92a6a72f145c28a8448a7270bbc188538780864e4a9bcc3eb06894dbe0928150a6cf0b4c16a8281256f083c2ad51cb83ba03748e552a795d62bb42788a4ea47f039c91f51bf87ca06345a450e5873a4372817c4b90ff21eea3a2c0e70be24ada39fc7450e7d34be38491a11a4f464c3094d19a37e1ec2680d38700f50cfe69792a71a4e1a5c9538d271a024d9c69790e50ac640bc41987c11a320cfa9b3c44d26aa348a680cd2f254e340402090e50ac6349c23383430f761ca481786971a4d4a9e9538d2ea6ab145c28a933aa2df18d48b7533b824e110a990c6850991112619c8448a54f346495352d3855607ea953d0e50086158c1a087bb0e5240bc68ac68522f1340e68a91771a0534661ed91e51a3234aa8f2c5150a32478e2db83d0a1cb145c28c838107260e1466a8d1521bb018c1bc502f8ac6145c28c931b1a2a45dc68185830b460e041c9837900c6335268cc3dd07d63462814c06d23c93f8e38b86a69e2f4a042d04ef1a59a45c275ac1b723c5391638c91da9c7715849aa420380b6080a2e4c08d07ca172271cc23b109538b615082ab1c8d38a629d84349b8b16e46e24dd98e8e43923cdc7ef0f3536e62118db89b8b0bbc1184dc18d72138a6dcc4e309a60f946524db589a632926d8d0dd1b4b1d6442c86529b3316e42f24d91848e1e326c3c56503f135362db83d48697170c1eb4141809a012402785770aea0d341a581411a9a11746acc45720bd354e04683e70175353e2678d390e2e1c026a6cf6508aa3d7a69cc4cf0cea131a396c247045d10ce8ee81f8828300bc009801102821cb469c84331d7d352e2c18057040510ce2198f62990b0bbc14a44338a82157429f8f65047607e43b9883b0ede0cc431084331eae16ac1f388210ba6165c6424d3f860e0a52219c621047607e43b787e90e4a0f5c1ea84d1080a10d4217800b08e60df42198f4a9a770a847984d398aba396472d8e390c420a9c8798775108635c269bc581071a01641b14d258b5a08e481448518b064a9a3f8c581071a168a396c11b26e510ce1c688508283150c29f802f002a00447b0814120c61574310843320f23c2c11d82ab0e5a212a219c5410aba14fc0178d251d663c5c15587f10c42046c0178013002210cc21a847309a20df41eb902d208a01640468d369a4b15746928efe8fe34d9c3f84d378556188408d83310e46003c42987f11a413496310811b04760aac425876f0eea1fa44218d21886619442398d138d0a132a687c5ad03f2454481441418942108c687837d08e643646908d1302824202690c1411e31344e08d81411a263ac48794d1385320a7c1498fe28283046c31084330fe21d6c15581409a1f343c778902d205e08ec8af4d0f823611d4564838b1d663ad47228621047610cc9bc884a9a170fb41a04d058d024b4a67fc01b07a933d61bb837f00c60eaa678c04303f9338e01d80351c752f96855877097171c3429147398ae208ce02181fa839f33c41198d871a1e34ec01f829f02322e2c6da8be519ae37140e7876f03f615ac3698dc0839f09c40e7831f063242943cb827b0a6e187431682051b62014c02b805b19c63694022810f073a120c136844122e20de439c936e99af15bc31181fb04f61e5c3b74cd399a61dbc0fd85330a5e09ec3be820099a742943cb932097cb33c46c382b904e12e2e6788d87171634ec2318db8971709c418e82b9153908ce6788271063a010c2b88b8b1a1633fc14f811917ca341415c81fb0ede42943cb827b0a6e187431682051a42014c02b805b19a6344c1198d2508ce2a72119c31b063e0e74241837d22e21524011823297cb2f942368d28971736445c58d3908da36625c5cd911a6e2e2c66b846d1aa5335e6c88d371c5a2e2e67a8d4f04e2160c2b88043039e0c7418f831908d6114c22f8d591a96353431a82b9053607ec3b790a50f2e08041028d170016014c02d8cd704ee34fc0878219073a120c1bc826d1716110439c833d171933d62b88043053e11b423381fb0ede429471482710b06345c15c8cf5040a0114029805b1bb2043c1ce80869afb075c9334d37a67634dc2368d7c9b234cec6bb8be51b21484e3118652987f15c4021921297cb09c415c831b063a0c7c61f8be504322e4298fd31f02854e3e08f938ea72b15c402181f8a7271cc41a2538f8c5a10d23cec79d0ed9218e1f48862a6ff049c0a6534d89a610d2990c2010a6e09ea6dfc8530c9933ee1c98ea499e309bc67885710ade4e841578dc499e34d3467d8e191b56010c6788dbf1a4233fc08d845b054a4c826dfcdbf1aa54df600a936f8046034271bc5ad0ba536fe9a68dbf08b637e26dfc0431b7e0aac0fd87770eb21f0486f8e37030e05129b4c045010e4cd600d80d09b7f010c6df82a503f61ddc3ac87c102860d140c38e3787b6034a696c04526d133f600a8023019d33c670c8d4504e203ec6d5804319f64d3415281fb0eee1d6439a8e351a5a38dc67e845b021e33c267ec271008603ec15281fb0eee1cd471a87c10eb233f41a24dbf822e36fa67ec3db054a010c087934d06360c746788cfd023618dc0a18297030e4a6600a802301a9)))) (q (q (ReplayFast.packedGroup 6 0xe9a64ac6f90dd61a9c6db8e030a2e1a5c64a84751bf9340e68182131ac934260708e029a0703843b38359074e2bac6db8ac899df046c991435d807e4c7a070c0e106ba36ba66ac1a322f90d763b38cd5071a0d74575875a86bb35241ae8d1f056637ca66ad31119dd2b861ae8d1e81c3340c0708cd515c235746a482b306760d746a486d31a66011c695840308a60fa46f18c2299ab1d9c2b1803719aa0d746a486d31a6637c40fd81f9053608dc6868d0905de4eba66ac0370ece0e142b18aeb1b42355a570c767070a158c66a835d00722b82681c0e122de348c1ae80390ece0e142b18aeb06861f0c3bc803919b503863b383850ac6038468a85630a26145c6a48d971a0535763b383850ac634560208ae195d60d0c3e1877919b503863b38ae1070a158c070804306861eec3948d150b452b863b38aeb08a635240258d5d05320a6c5708d9a9abb158c68a86a89ab7134c71485c89a6b212c8a888569a074c843544cfb8d0a430266dc2a503f52bae66d8aeb1c0d339e1f880e499b745bc7038cd188de3872667cd370f9a1dda650c0331aad2bae22b8dfc95c3068c85347678a32145c6b291771ba11d6e2b282a526e6002c6c5453983464a2a214c03f25a50cfe1c090b0827b117432840fda47207ea070c57b0b0616040708cdb2756357a070c0e10852128467340e18b02160c19f81cd0a2e1be428c8cfb194203846a4829b1a0645dc16a908d1ab503862c0858319f632846b48cd101fa0e4c01b8ccf0a5e14e428985150a3245bc8bc8d350d0a116c08d834315da2b8457587b90f861eec070875b0e861ca409e80770b4e05b427880550e121d9a668c33f0af633441528d03867e0a642c0858306ba3524681829b2202363267dc2a7067d334628b851907320dda667c5170a3233448bb8cce994720ec2e744298b02160c65184291941328e2c08583089e11a46518d34885316042c1916f1a6a112c2144ce78d2e1be437586a715e1191e021838f0c8d328e9aa8d48867f0cfc2c085831ad21be437586a70d2e144c580851715ee128c578433f8b06160429785130a2e339c9cb8ca319b60cfc69a84c72326046c22d8cfa9a6b145c28c8d6722ee375219fc33f1a91328e67393970b0235746ea833f194635ac01f852f0a26145c9d680fd21ca1ddc3e08d350685439601f8ea58a5e07ea6b5c5810b06116c22e80fd26223282673c33f1946339c6afc5811ba1339e2c1852f0af6145c28a851922ee0ddc8a68d5b07020e6400e811901fa3a9422d84431acd336e28b851919ce45dc66d433f8b06160409a835d1a06144c28b90e5098e0e0419f8d6b1abe010c01a80fd07324c346734d5f8702160429781fb0eee1f046af919381fa0e646e84d5f8a5e145428c834107b60f7c89c8d5ea1cb1bac28985170df21a842644d038a2e14646814e318086191a715c097045d38862dc87e49b2f0a649aa829b2202365a70fc2991be7068c0a74deb8e861f3a6f1c29902a20a6c0928d0c9b6b114c1ee8db4867f383c2b28d4926aa0d7428a8de300860cfc0fd8cf70eee1f041a083431bd6114c7034de39a920d746f98de31a2137ce9d48dae9bd738841ee8dea9bc735241ae93a91a3d377e2ba804d267d376e02690b09baf145428c83f3227136de1c483851b6d372e15c82009b07008c009814c9adb0e3c97b928106813506310865086bb35041ae8e169ad7145c28c85830b0235b21aecd8306ba35048a48d6b1c1e372c1f78e069b9716b42b285d7007615946e54d839b060d726e5c8410ef230f26c1d1491af535ae11d82351b0535061ae91491a8208d46bd4d4186ba47941f883db0076383c2b28d410f8635aa6a0c03b1a82383a6dec39310b935b66ef91771ad936e61538a929b5319ac4134b5f96be02bc51a4da78b0616826b7c5b9046135ae6d7834107260e141c78dd119de35747014d418aca4e6269ac381098d0d761ae8d489947145c28c85830b0234d48bb8d40969f2d3c2788cae86bb4d546fe835d1c0e328c661c4551c39328e1ae8e071bd2134c65186eb0df214543508cc29947381c1ae8de926aa345428985170a2a35ac7158e270896328a6b5ce0f0d1e387c22a939a9abf145c28c85830b02357c8bb8dca9abb145c28c90e48e7f03740ee818ba41e040a07ec5170a32160c2c08d5d22ee369a05cc18b01fa1cfc05c482f905e21526b4c5170a3235a48bb8dd69947134c65f84ab1979328628b85191ade45dc6f1442b89a6330a214c5170a32160c2c08d6b22ee376a1aec0a71a924edc6d48db91b7a0fec1f0803d1c1e158c8b78e21011a0cbc28b85150a3237cc6518ca519420d14214842b07621ee4391882100a60d749d84df39be60f848b78e210a2e14545e18425178137ce11d86d31c6136e66d4916f0de637cc8c98dfd08a636e28c9c3e522de14546d984d30da6370c11d8bc29be7029c1fd4deda32618426d4cda90da637ca6d4d16f1bd637b46d4845307d6029c2e3823b08022efa9cdc4d30a2a145c65e939b1c054ede0538f230da60ffa9dac03b03f14ece269938ea76315ec8a68ddaa75f18dc09282b1052933c62b88cf08e7f1cfc03a4db18c4236c29a8c04d0aea4d429d6c5130a2e0e7c26353ab80c6453258dcc27163613c461253a987ee3c8a9d3c57523594e961f08344a7470d149088cf090e308e443851498a2a) (ReplayFast.packedGroup 6 0x16f4117546f813e0742a36d17504212ba62558ae8a37b294409c8a8e8a3f147c8de546b8022006c06a428d805600a4146918ea8d3012ca33c0d500460532a32c1ef03e225b49ee8946a8c717846af546182ae0b5a8b0c50b22c2230aa2fc5bd0459517602f8164a8b70e7c1fc4cf599ea0e82a2cc4af14bd23fe47f88fd0ab54a761ad8525253a4812a2bc01f06f5515606d8b74a8a7152c2a886029057144490486b310552e0e5bf83af170551462f086d4a86350c4537544f8aa6180aa26c16b22b5512e26192e4a89307b40f882d0a88f16f4715482b900220aaa22c5b30bc9366e2fe8d9a9ed73dac2268f46a887006401380d49e9f3d047a783871ca5510637f86fd21720532a1dc207287550fea1c8d04a87b012c0a6543b85020b4224bc339066a125aa1cc1f1067219042ad5431a8622992451c89f1146156aa1bc28105a550d652c8a6502722902a19d09d093950c62588a6aa85f18d4332542d80220842a15c17b088d325605a8c94a8271274a098496a853026c11747dfa0aa3fd41c2901a881f48243ef924482b3039c0ac835b0cde103aa13ca5d05be2962a12c2ef0459508e3828524960f02c4583451fa262147aa10c27d1f0d507e7db83931f4550760b182d688ff056423f47658eca148aa0dc059265237ae6f58074a8333bfc3488f02a82f38fc77f83931dc1505637486f70d411f86180830b05291eae3bf8202881f1f84207460b83c2375a1cbc7030b3a12b430587ab072d504e0ae8446a8230cf427f8ee4a81f3d047a783851ee145e6011817722f13ea67d483851f4543968728ffca81b02d427e91bc8e4f1cf439351bd83b246f2a05c4e909c605fc8b84cb189fa32c2a04c7090a4931ee2798c7aa80f1c2428e53bb8b3a4eea7f4d177074906c60d8840e9d0b3fa474252f1a5e201ca9ddc4b5277550162c0938a868b010c1a253c780b24f1c9b85403a17205929ddc70927761492680c0351a0150061b48602a7ff04b40e853fd82c60b529fdc4bf0d4d4fe600e80868f571eac42653f79d4241841c69020a7eb3acc8088387205939be0218e6ea68b4d143b942038b0e080a9f9c1b909394fc60dc90cea7df0e2c80f53cd825a4f329f6d2cd088d39be398933e9bb300ec6ec8d749c5b38b472d829f1cdd4fae17782b4a7d30aac2388d66938f275c4e282db138d4f9e5488b0305b62a82642c2af19094f9625684b315d14f5e04a93d6a7c7012404353e180be127a9efceab16054f760c182faa7b7450403d4eab95fe12c45774e859d563a1473b53d980d6122c1be53cd85e20a529d0c01127412e569e68b9505b22eaa9ebc19b01991f361ef885c8eff1dfc3e69108a7ab02540cd80d4a763004c9d853d385ba296a9e8c6e90dee198435053cf85ea08c29e6c2db05be2e229e5c4b514bd4f261c683931fd54f1e3a08074a2c31acc8b053c5804603329e1c20705a94f063a38d52a77f00dc03a93bda28221729ddc8191092182a9dcc2550c054ede04b80d0a763006c04353ad82520a4a9d5c04501a14e96031837a9e2f3c5c1a053a3828602f600680bca73709541164d6d8ac635b29b2c56b26c93bc68b78ef0a66f0aa499b532b8b7646ba145c55705154c3633c930c9ae315846b84d0d89da3432323c5630c8d335e1508cd6a3ff00fc9954ddd8bde3772354c5630d51362e1528d8aa1cf076c8ff41a9895606a270ec31f21cd37c670e8df0918707644614db1a32236c26c6c1dd1b19359e2b88d669a1313c46845399821e4aa261ec03b1879336e01f8cdaa72f00f49d24d0388ae340a9bcc03d26f14d3e185934ea70b0c5c9c2524581ce4912904c17324114e360ed9232a38707748e150b58a1642d299fc571267d45f60af917ca69b00d46c34ce38086338a97fc67925fd21ae195886a90d30cac43450998a2a426299fc04306814c862c085831f1136f62b18dbca37701341f991ba8ecf11743b3531f8b5a088a986c5590aae4274016837109394bde0238577073642c2119c56304654a5e3409296a5a705ec27352ab83c614a221cc6bd08714a4e0358378a50307040dc81a4887305ec21c84e6a4cf16ec1ec52018b120dea8c9c06703a145f610682d4a2f305440d240eb83c203ac0e85151a2a245e470e838d1ff145e66f88e72a2a345346f88e70a29b38747f350e5a0460e1483150919cc238fc4308ea09c5304641ae4d3b9a760a7c1558fdc9a7734ec7b24e1d87260e1c80f4df19d3e0e147414de3a4820a526ebc51901da07426eac1ed066a164489648c389e21482460c8c11186156a6e8c1d703b627023f5c8090fd536de21284f51ed136c68488b009b4317b406e87b30f621d443e888492402040a6cdc5f90ab5365e1df92930a5606dc0dd84e90de21e026c6c0db255646826b5c1d90e1a499a6b4c0dd0bda103a6b3c0432745359604b82309abf1ba437886d49abb1c3c34f4d2b83c203248a34d238bda34ba684c16d1a113436251886d24d2147a684c1d9032932560eb91bc991b0b745804aeb8886150c9c64767807e0aac6d840e181c2380c8b78dfd192a2b843b380e1071211d46b283590a2e35245758c8d04260ea2570c13515c1325664a916f1a1234343b34d158aee4d1a686cdd71c0e34346fe84d31bd134366fe85170a2a11d42258cbc9a07046c9a64c958ece0d640708d031a924d546b28c950426)) (q (ReplayFast.packedGroup 6 0x3ecc2b58c4ca99b4b3422147898b9a1e22a65c017004a03528d9c5cd2365532610c923ea93b1674309549583be231a589d3ff16261c1c1914c8d991a2a7a9f6c6e90a554f4637f86fd27d94efe0eb8a4a915b22b446953679ed211647a152cb80b24efa95bc56518994a769658acd15da12cc5804e6f8ae239ba88cd4cb157d376616e8a9898ef04940a64c71843209025f5c1ed04290e5e2c5855a847b0c3c9e885e3242a0974134944f047a09942d985c70bce1bdc95b8305192e32c4a249367045a06e40e48dd900e2084c0408085293a446491b83c315864b3c1cb94850e0a46cc5f58c6118f24a74638439798fe317c63b839718dd4ade11e8265246e2b0c12e826927a24adc0428305047a0994a4a94c9299712c455c54c98e0a16cc90a92371d560fc437883f71d6a13a42f38a7514922a545528abd062e19ac8b05495a42a08f41328abea56f48dc11e826515864854134823d04ca171c2f392b6a7a30c3c2d982690bca4f4411e825d04ca171c2f394c7292a02142e385b30bca179ca4a85751d55525656192b794922afc0ec92b6a9131c248d954699b622ae29ddca49156a2afc52e8aa503b202d4a4452b795824eec559423d861e08f28c8c2dd1155446665893e5038202923c5c1df0c1b1c342929119256908f62d9825d04d21e2c042823d298e48dc8c8860ca46f1ba437b8ce8a32312841d494011b622bc25c5c5832715230e32f86a28f171bdc134860d094208f4a6382650b8e1ba42f386a716261ec442492cb0f15183611e8265298e4ffc12e82690b8e1ba437b88c30d421834589870d246d183637486f70d421832574c84f239d230e9ff865f16261ecc40d8b8b0c1b2fec666921d16d508f613294c727fe08f42f1825d04d2513c2d986f70e0e18340429367256e0c1419187ad0f4a12842d986f107560ea41fb83f128023ad48c884e915d2230a9b3ccb1289237643d752b784ca531c95b82dd148e466454e52b7953e1a146464eab874a0eaca0084c8965b2ba457648c397a6315465f91f317f118363838265298e4ffc191868504d21c1ca6385c70bce1ec4424860d0f66206c34282690e0e0994a6393ff047a178c12e944f0b661bdc5968305289208b464b84cd196207040dc81c902b6376408a88c3212a0a040528d9b07e2437429287df1599376606080c7213532c6a249366992f51240b193fd286e4ada626c2351bb12cb62f385c704d2531c13293ff05ba2cb23d7c1b90392045211ec5b304d217949e894c704ca171c2f393ff047a1ebc5894b8b8e1a14923d7c7b110921ebc3c5870d0c2232c45b64b13a7fe4ad48e78ccc8f5f1ecc3d8881b10922e2c3c5d4c5199908f6a63825d04d216cc2f2947b0aea4f4411e8085162508f611e870704ca531c9ff825d04d216cc2f2947b01da15d433193d10a8e171c2f386f7060a0c8c11687b30f5a1ec440d87a510920b743c58b2d11860ab4267860d0f5d230e16982d10372084c08a47af8dee1c1c12e8269289e1bc42f382b504de1ebc10982d527fa070422284e7189a4604461918d09fa3292626d4c920a51ebe07686f71d6a01449f280a508220f347428ac9231a313488b8c968c1b3aac965860d0b3a2b323c5ca4b292a2942290c4650c8d08f6a6385b304d217942ba93d104ba51ec0878b130b6609a42f2810f042a0b74088870704ca531c9ff825d28f6198c2e385e7165a0c1419187b30f5e1ec440d87630f162124a34823d1d561a5c306423d8bce029c11e86ff056a0b1c6eb81670a4253248c684fd15a908f6525823d292b4eec5294b2d952e2a7c9dd8aa096270e94a4a83aa8a4314840ca823d961a2cb4589821904795326656860d0b3a323c27f8c86995b331427f8caca7974f2c5354b9385ba2e4aa63c6e923b55316385861087470cd419983a2a7ff52140eb8a5082fb1bc40be93ff05f55276040949ca9731284a5c54018b125002947d117251e4abaa61c5bb0ab546e60ee80b109fa46e2a60caf71d0952fe1d78ef4a97b43ec68254bb80b608128c1d1830ab552e6a1992ce905713cc41554b7a0b21a4482a54b583be1492a44c4fd0a3d46ae37f86fd291246ac108543f8bf20da4a1f54b38262111aa58c9c513920b7c4eb54af854e52b67fe9023070e3a8a9f9d3f3219d52ae0228086a7034e044eb54a9836e14aaa53c1b905a9529691c81f6a9470e149b84a4794920b7452348ad916a0b7445654a180763b02a4ed09b0dfe1bf437b82d7293a07429ffc6ff0dfa04a49ff549f808600fc7a0549d83e204b484a549b8a9e1554301544f866a513aa4cc5750749525e2c4837ea92b0da426454938c6e0a4aa27c337289e5246076841aa91f00d466b548d806200cc76050db80b2436aa45caa105ba2b02968c56b1b153a467488ead1cee15ac968548980d251b2a43ce9b20360e3482a548583be076452453e5a2fa4b5a253cac91596129c5684af7a7ca2bc42528af6a9073a6c7fa839320a952062c48376a8f714fca3d52d187be39ba967d2cf25a150ce24b9432a8ff0b7c54353bf8ac64efaa3ec56b1a01311616f8c44a8f7150430152d98dfe1bf437b806f093e0ce496c544f8a9a513aa36c6ff0de21bf4374946ca8f316ec1ea5477812a024c0e85475809a0332874c6ff0dfa517ca1490e8a8e704b4178828e8903019c1bd41b18cd20d6c0d88480a8e3) (q (ReplayFast.packedGroup 6 0x16441bd526d85ee49b2a6fc63d0c721c02318c6330c621c02a6ec6bb05f5536e0ea9226a313039c8c454d98ce619c42ad54d78e1e535669c86a0a9a716e46b2510d86d244340e4841ea8f709b407b860128f5357635c86b50dde13046ae865d28260dbc89652df8e124b7aa68c3cd0841217e38786d48dbf0da496146998e064b7c40b881910be212434c86df0c25533e248806b06f901ee33a849c80f301ec0008078902315b440886231b49531e38c84c30a4d530e2db83d8a9730ddca4094b38b1a1c02a4ec3ff07f652362ba90b0895b426435c92550da906c625681b0a90b07b412c547b883a515e8888258a89f076c427544b80ce0de2a23c5ef287551060ed83229b43076c3858da10645189e2f786110c4e0912a1dc70329394cf610c93da9c1f17c49218e0f0489211e28883170be24cf412241b18bda1c0c2ce8613108e21343fa81b0a7a34f447b05437807e07eca19c757027506c63e881b0a83f18d4220541b8a9e515a9ffc25904d94ff62f6884ea3db47b408253ed81ba4c0a9f0c37706fa019c3c052bb809e0d420d3c2190e1617bc0d38243035606bc95d41a78f2244cc3d387ad05da069c8e753dba47e490c707c7d10f2503860708e0e99df1c6486741458ae2116c677413f828a001409f53d19e7a0e147a54b3589f613b459a47678ade1d9a71ac0331c6906a627681a89f4b16f47d253b98cf650da9cdc67b287548162f89204a6d716f49cd5343806a442a61ec56b18794cbe38c944aa5ff1ae48f452d98d024ff2965c15d25fd4b1e36092c6880f144420340b9806202e2820c06327c136c636982b49957401c78483e120812d3e5a78caa965b36c45968af0a4c7234446384ab1181492e07380b5256548de82b908523453f267868fc9046a3c02900c4a314cd3b4611d82371da147e64d889b7084a26aa8fad1f51fce0e247fc51f5871e0e0c80f51dd9fea0fac77d51b180c648028d1cefb1f664adc82a5105a1923e14233844d1ed9411663a8b3309e231ca404c58908224e923dec50110121ef277ac3dd1de940b627b84fd197d40ae05084df030937862b880431bc13b5e04c83f501a939067208ed69fc3413480c838d1d313f267868fb89f83502c6a6802322e2468a6f6c1e7228d215e3848ded280d1e1e2d8878710ad3efe38491b10c213e962c593b89ed312c48cc4f0d846e47d2755c565071a01647554ed79f8208d4786484f909e473a754d47b2889213e42794c49d2f114423190709d2311a4230844f1ed139b68d18d4c9cc711ac2298ea89cb7058c2644cf18aea5112650ccf10ae2010c9314c9599e2484499f4b138aca15ac2b890109187230c7248e5108b2396a461c8c308e2116c75448c39cfe117473a43a3846e457a1cbc6630cb6463a11ed41f1cc101d612e83a3010a08f458980751186485494e839707b603ec74894ce87470e5c11e8b1300ea230c90a82990de21ba4132825d0daa0c1415986630cb60abc10a81ed0b1632541d194c307fd3256a2f83db01f61bdc94e8e6301f61ebc1698c9495370b7454d4c959942157c7858c951f7d3286650948d1df602ec7d94e639e1a3ab47e080311cd9390611b8ed6994339047298ca11cc53a462de83050459095612a9470872f2c4c06380c1019208f403a921507b603ec37b825d04d2043c0848111288e513c4618f5503da162c9f291ab28da007403683a9286652e41cb94c11d2e3a4406b83bf060a0612461c6e90dee230a7aac10f04293aae01a910503f53a9620880d69d2315ac748885d1f4a08dc680485d90ba00dc9ed4e97a01640ac83c92cb1d593a4673182371d2101d691b80749d2b08ec8ee4e878c421932740c641296539b60458235268539ae99781f480eb485403a8e67810a133a72fc03f1c9110ee2b581fa872f0fcc858841b28f501d6589823d242a133c03a825d04d210ec1a3825d04d2513c11e8b13072e0ffa650c039017716b411c808b249602ea1cbc6f10dd216ec36a865b042a07b41cb4c9584721cae64a8a5c88773aac2dd83fc80eb09741348b13047a4854267944f099203ec06480c10212044406393ed0dfe1bf4264949b213a0744a299441288e11cc267838107b60a6437886f727fe4b6424f858b27a210ec26f93e50c0613448fc8297005a16a40298ca10e56157c03a8e5f0b020d943e7877919b6393a72fce5f1d0e392c74082371ccb00fc9b54075806a01d439e877122151cae7338e891cca39ac72b8e95065a1caa733ce67006a01d439d873d0e4a1dc475283649ccf4b447a94ca199423d5474b8e671cda3964197872b81220eec08c803f0e553d567aa803528353d567aa85651b1532867bd8eb3208a40b47e48fe1007e0cbc0488ca102321c9a9ffc4cf0b120e6406b83f8a7db2c4c90a810904ba09a42fc836908360fcc7554af78cc615e2253caf7094d4f4e9ff9484962748dc589451f83b2147a68cc70b1a324742652c4f119494eee38585cd15d21842656c1bb27d932569e98a6e948f291c52a4b1384d20994a638305061e2c4c187830527752c4e2f38b130f62212464a8cad29a2293427d8ad4a9a313f427c8a4e995b32b45e28b0d09fe2f4a656ccad22322b6a656ccad16d132569108a6b16261ecc3b18adb155a325452853bb95864eea8d9c709236544662e694c4958744645615485a90a2afaa67cefb20ae) (ReplayFast.packedGroup 6 0x1f32489c5ef0bda244c210897ea77b4ef403b54bb8dde1b9435145878b0e52ea7bacf7508b641aaafac267116957ce2f791b2abe313bc20755efabba009c19980c92ad557b619a8337292144162509104abd7036caf4c1dd0201579e38b86a0abcb0cd419b95d4abc702141d24d2786660cdc0648400935f07747df48c5918a480c45847618ec234224a0c9411a0a26ba447c5c70c2121f643e8d05111d26fe693851c937b578c4de8709137d578e3818705137557861ef9034abbf096c45a55dd866e0ce46e055db8bda5222aecc675092d479e91880270666006419b80cd07f544be06e83e107da479c89792d48843180419a833701ee1082aebd067200e116483b55d58bee1062ae9d2e1241648fa863c0f7218d574649d8d051341573e12f822eab9b11ec87d812d02a9572e31e8440ab9315cc2f255c78cca34ea26ec70109ba5652ae2c6610d49570e16a95c18b1a1a049ac51c582d613f405a91c4ab7f13ec8e255bd9fea41642388f5cab7713bc27e84f916b156e62c6867526b156de2fb91b099df079c67755b58b6616d438047318ae21cc2ad9ca5302722a42ad3c70f0d4d2a86ad38aa0ab630a942338e30ab5f18d422355ad8dee1ba435343cf81e20f3aad5c6570cba156a398c0430e614e763b8853527391cc63988342ab531c6cac155a795220b6456055a5863e03bc05081d0a0fb3d242308f429efb41f47b984651ef941f6233847120f9568e2c6867506fd56860048222ab3f55bc77f559d8cea126aacdcf4508d2404a6d1c3f51b4510f619a836f02ba126c21e855aa847158c2c18f169573293c55c43cf879e1e02718c5711c61507687d8f8682830d440a0834e9047076427885228f8f173427e8fbe8f0b0774a11476b8d025072397c7851a491c8e2c18ce4885b016419887250e4610b4994442780b2160419880310abe022c2d688230ed61f1c3978427265156662c88f8704212c1e58389f0ab2f028c2e1822eab2b537c223559387de3f5aac8d0ad29dd47b60ed80af23d952f6a5e8f86ab1f03347e4558d87020d3aac5c117088d4de62359378a4371ecc3e885ed01ba486c06e87b30f621d44424810125aa029c2e383fea48f145c9234803a4820a5a3f1c0b51af9136e1d786b302e6482426d880303561f8c20642e982d60ba28d3c6210236469aac4d0b902a1547e178829681ff03fc0d58104a4d313bc1d784db8a4649a426d4a4faa3e293c5324aab898614b2527c25b14f609944e7830d149e48641808aaaab0f0f14a05551f84ce2bbaa37c3f52a3d026e115809b28dd561632f86a4ab0719dc35355818bde1c2469392deaaff1c2492692dea433075490c5571aae23c0aabece811a0955ee1cf927c92cf259c4b2802c917722ec45c802caaf3084c96c55779f0e132aabacadf05be2a22a79c11f29e555ce2b281f6aae33ff41f69064aadf3fe41f69060aadb16dc1eb5403a8060742ab5c3fb2986100aab4cfc90e55559e82b903307ce3beaa42c1ef29093dae11d8f6a9f4f19dc169427f84fe0b3a768ced11f4e08d477453c18ad6438461e5069a7821dda7b5cf6b1ee6402c22d90689ed73dac2338451200555960ed89d282b317c40ac55638b5a175aab0c5830572168c41690a50f2e0814005827a9beb0acc0a74d618ade37d46b044358c4210d2aafc04d019d55762b2934d24721fc28fdc4f5255e47ec436480181b61da23f9c8010fe5556e18f85ff0e0147160ec91c4aab30abc7c3554b8bc2186a0c0c1812a955436022950caaaf1c4430d55559f0e3a0486c52fb87325532758d2fb007e0464758555384ca3172aa8c6330c6a4b4aaa7c357225154e61d09539075155362bb834eaa8f0cdc2bb90b1069e005caa3510d8dd21b9c886554b82fe00b28a3c1e1228d552604287aeaa8f0f042ad54a98832106c37b81c9093d4a1e20c841b0de24a1a901c18324051b0638994a9236d1af635e86c10ab551463889450aa8b03b420f5543809e42c2aa0c6f70822127aa9fc01700520532a9ec80b0a0554ee38c8526aa7301241ab55378b6a16dc27155358c2e1c023f7c7ef10b14d6e1ce935a8b63144428680910b620ef2663c5110a1a143c2858cc706d232daa99c10f26d154c63898526aa5f541ca7e9514aa5b17dca95c7170c3554a633a869eaa4f02648775525821e52aca91c01d029912062098480aa430e749514ed780963b5aa8fc09900960342a8ec3f52a370264068551985564d0aa8bc04726fd5416288850d2a095456286850b0a01544e0c3937eaa2314342878621085d34b60878d2caa1f04346eb47eb8a1a143c31084552a1e1fac217550f8a1a142c22a8500aa1b0264016550b803a45c2a84c7fb0f95541e288850d0b560ed21afc5110a1e0d7aa82c08d076d45a68b49500aa07063428155018a1a143c08d8430a9ff0edca7ed0bf100d53ee1fb80d2867f013c19f518386660d1c8c154f98e3a149aa7bc71d22290d8602c8360a9eb013c2ba83f106ad3b5e0d18ed6886f18b421b416f8f06023c112816f0e4553ce316827aa9e31a5c1ca85a6a9df16ac1dd51598bee45643c64e0f81ce383aa76c6570cba366aa75c31d0cee1c021a5c0a30695538603694e0a9d319d435054e78e3a17dc29581bb083d539600b802501a1422e8458210a9c70aac1508f2c9ddf3b8c77783851e152c1e0598b06a9c3))))) (q (q (q (ReplayFast.packedGroup 6 0x173447c426b866e09ac821442787b6109a194c333066e0ce481e900107c23c12135c335066e0ce41d794a9129d098e0158951060e234c13189ab0e0600ac4a888e706720cdc90189a5060222d4135890684c7241c46982630e0e0ce419b802b12a2480c4d2826b060e239a135c16d09ee1f8a131c02b12a20ce419b9203134a0f6c45a826b111a098c18388e701625794a5f899084c7009c00c80d083531c9c03b402babba098c0d48713004e006419a8337244a0ca429591db0376033c20d802b0cd2239c47184f325cd19a639084f70cd2581c44646698aae15142a9854d0cd2230497e88bc8cd30cd419c8d0511591666770960b1df11476194802b8056008401380191175098e0d480270666006419b92250652261c13180d52251098e13181a90652109e2a285530bc90ca619983372c11098e4d281a911a6242c1998337244a23ac0b591e7130e510c27f80b522521b4c781864912560c2c45a92f90e0e35f444941a991a60ca40d489a5136a242c199833704c6261c2f083f884c71c1424b84f904c6224c0ee84db0a4a246c40f95df0f6a5102131c26b244222d20d4c2630652109c0d495f489b707743c280b324d506a628e8497233a204c3ff81a92412579426d41a991a60cd419c89810352260c68282dd1269147627684ef1301136e4698991035219a2131c4270652262c28e88d30e0e26a427995e51336482426d88050be21ed448e944104c514764c589a909e6577c48e95e5081e266a213c3290bc20ccc19b83f88653234c19a8337067226f42138329135626ec4db81a9136234144a1851d05ba577c48f85f12952267a28ec335067206a44d88d05128619ac359850b09da0c5424b833722c2209c4788813216a0774a5495ef11350ca621383db137a0c544698497065214744d289b5127e142c4148997084257b448d88930bde077496f89ad2b02204ca4485950b32209c35786b121ed20a641491330bda21f424b94b5103e1ed40ef832290fb577c48d80e7239a242a414c5ed092e204c422918d25be23ac449888f1a4d147628e88ca8e6f109423f451d937a234c39b88752bda14742f685ef132224540d495df0cd30b7449b451d937a234c19a83390a3a20a4334866b2ba120a6359850d062a125c41391611026239ca5a957e8a3b26f439b88750d66143418a88d3092e0cd419c81a909da147440988270cd620a42ce882b126634144bb482b86660cd4af14829892e26fa39bc1730d66143418a88d3092e077496f88130e6e19a468688288e6f125c96f88130a1a234c19a83390e6e2684682893b0cd620a641385ed0bde245c4c84737892e4b7c409850d09da1cdc414866b104e17b42f7899308422462414c49725be204c41588270d1634ba39bc49725be207c40981dd066a0ce439b882b104e199c24f81570e66036c06e8828905717b42f78829926e10844884737892e4b7c409866b104e17b42f7960f066a0cdc19c94a91229109e4de831511a60cd419c882b084e26044c5898d1226261c44381a90a1613b435991a11282260a213c8d3066a0cdc19c8da92c22109c4d589bb136e06a4a5489b0884f36a4b088421137a109c46586b30a1a10844de831511a6125c19a833709de147440d87372c0220a239bc6690cd6244439b887c884f0c54469849706660cd419b8339134a26d448d893f112613e4285851d01b656042f781dd1b1a204c40c8fbf2266209c3a783e707da090c35781031fca109c7f74da9937a125c19991b32bbe36a42f684db134a26d448d889309f2077494f8d8d1f7e029c89151b3937a125c93484db134a26d44db889309f214740ef929f10323efc3a7960c9b5326ec4db95f1123d20aeaf696111b5220ac8d985ed0be2247a8d9c9bd092e136c4d289b5136e13e4a03881910924964485493f866a0ce4334866b127d36a628889bd062a234c24b8335067226044c5898d1226261c0d484ed0d66260c4a09406905757b4b088511137a0c5446983350672577c41589811316263448989870352077c27686b3130642d44a0cd05102636a449a482babbe57b4b0889bd092e49a426d89b5136e077c8d9890a89b720ac27784da90570c544698941105626a2934c6dd0bda26ec4db81df02e649a2b08c9bd062a234c24b89911336267c4cb850b035213b435989370a3a19ac40d88290bde2454b07c2dd2bbd58361f392e0a3cf4be48f3560b88b23c0ab04c3fb004e006491292150199581e0588efca5fb0cdc19c92fcaaff0c3445a49ad83ba55fa499c9330b3a250a4a0c335067219a43358940918b0cdc19c88c4926f0cd419c89371a0a264a43ec335067221f2488c335067224446828918927f26b4682893e88a31144800560588963cfab01c0dd260158062f38418abf70d6c90255d98e16184a24bc4972bb222dc25288beabb31284afd48979036208a24bd601092e22fc25095d92c05125e25084972c01098e1318896ac07232c25888d2ac03155c2a285530a9a230248bc421122d57fe06c841aabfb02c46c655fb86660cd41d04497892e1b9c19a833927e212626bec0af1af957e60e38700a70f19dc1685363857253cc3cc90ab0b0d4b7608d94369fe34d8c42d4ef78ad616ac96e81fc9dc715c49c34cab99563bdc7f883e51dc557de2ab85450aa615344514ef787ba0fac77b497f8b560f7c2e947cd8ad2) (ReplayFast.packedGroup 6 0x16923f9c5892965009e3f9802680330064ad5498d8032543235ec0190d79060600c81809317006492d4987803235724c2c01929b1260e00c920693030064a76439780320e5a4bdc019196125de00c8c9682eb00640ba497580324f924b7c0191b3525ae00c92ec92bf006496b4959803245aa4aac01924fd254600c91a4929f00648c749458032453a4a1c01921e9250600c9136927f0064887493b803244b249bc019213524d600c909c9267006484a402d803200b22adc0190ab524ae255878a923f0d5c1d3460d89424b94306491d89e235aa48dc67509823f8a48cc1c52bf1245e95e8984922b13241d4433383b20cca2a2c4610a89244e2f795d8922301b4acc490b8aca35fa473c24b11cd0a2e2ac828a920f1c34a5a4905825a547a47fc56d26f123e62b28cda91e3077cab2427f82b609fa475c09724d90f3e2fc83ce81e7006411f810501e51d960ec876491cf16f487448e58bfa50fa471c6351de10a2e33d828a91bb13fc81648d388d23a5a467c58b2355232e0828923043223d20b9c173255923160768780866b1c2419a48c1a44a132244ed191113a251245fc029002e054a45ed2b5226a091245dc94702d6236a3b5c50b020a0c5c0f881ed0e1a4ad43d987ad036a1dac41348b783b2455245ac23f04d922b60428214914f17bc384925d22ad22963d691330f660c5c06d81db0b0a0b140da489d85ba2342441c1e310d90876175821d05d921b638c852a8f435254459476b8cce5182161c1f103da4e1a10ec21d058518360f881ed0ed615642a385550a9e4e1c931440d8e1217b489e92e0820b2294082825d10e5041608287a1114a21b412f825b12e225a406e85ed11f6077407d802503de005c30685c71e1a563c0538101113a1d2c3ee840c8c1b03742f6870903ba1844a6d8fbf109a236c3e8840d881a0eb497f896d09da25aa082c7a1114a22b40ee870d10da03ec91092b50c1a128445387b110921ecc3a8831f003e00942a781ef002e240c45a80d9290a179c37e884f0c261734786897d014e03340cd8105034201c41ca81d112ea0ea41bf84912132220a45ac1dd0e1a03ec91092b50c1a128445389030f6221243d9875103de4c0c081922b014e02bc038897d1f923c34470860f072a25d41d583f125fe220e44184ed132922b6456825f01ba1c340f881ef2602243c05380af1f9223bc369830f125e34ec458c029002e0542456c86d04be2672453c7b30fa21d449f68da127fa486c8838d6907de01c41ac83a912e51e863d088a510da266412f89b904b609744b78895121a076c2f693ed0476213a451c8d509f6241244ec1ef1137417411b8fb491275374188488f8e22552a443c4fb1115220e445921b131d21f644189b310fa23b2441c88311d213b4472488389e213ec4d1487d89ea269a3d0c8a504ba1c4c452887d23d61e8400b8025019a21b42ac802903da4baca9881b7097a45c40aa956b10eb0e7c10a47a190da506c8f5825f0ab2151c2aa854f25d607a43d0888722a225d447f888311ba25e443a8962910f005c2a390b090fb229443e825f110d22360ed93fc910f097443685550a8e1794a72802507aa005caa7487d914a097445294e504be151c2aa81ef0bca3f24480486d81ee1804a4247f38fe621b243ac0af27d920ae13485e4905317b4402c1df109d0cde244837c8307060c19b47e38bf609623d0c017003e021a194c32925c51e16300947884f3081429b82788e6f120c81447278b8238aa358c0190e2e466a335c69b0d3a1c02334c6f70dd21a7a2a9cf85219244147ba454d9d0a154c2a683831d05155e828862d1fb9154e739854d87160e447f3454588ca113c800449788c2117c2259004866f07c40f786c505f50cd60ee923480571fa468140278cde1cda00cc02b01f6009c1c08018805700ac90a88748057232c01584970f150cce27d944c8057155c2a285530a9a228cafa88cf116a099443a95df114e00ac4589219061a2272013c027105622da013c8b706660cd41d28027119601c443a8337119e077424b95e5117a008438695f4866f077424b8335066e1c2496f881900421d3c45e95ff0205009e0138333066a130c1d0451d898e1a92213c14d0cbe0ad20c5c70f19d1008606e818a80330cd419980210032021c8a844258f6e482c2c244218f421dc21efc08704290ce638d871704d90ca684f87b684d719dc16a402b860222d2013c8bf04d6009c0158425118909ae19485570a8a154c2a68335067209aa194c02b1161009e01588b10aae15142a9854d066a0ce4013826b9182341418088ac804f11cc01384c9092e0ce48244263806e4ef20c8c30104d9009e28e802704c60ccc19b83391fda40c42299034804f009c01595e5117a0ebc462402784d600ac4af830707b6009c00c80d504d623c40c880b52bed06461358339066e00ac4af9203032226ec4788263136e13cc24b8333066e32ac194941123f212f44bd419184d60ce419b802b12be480c4db88f102da098c27983db11a6125c013833300321c148c688130fba0f7c48f9245133e57b4067889b065202c4772845b03210f7e19c8337240626dc21092e9133d09ae1ed85450aa6179413583db06660cdc8948307288509aeaee826300562564279842704d60ccc19b8339207a40041ef906e84d7098c01595dd12b213cc212895504d6)) (q (ReplayFast.packedGroup 6 0x175c6c7883e8043003c0b88191034e077408287090a1617bc8e08d690312491416280211f7e522426a84d703d1008608282d707620ecc19780db004246844ca8d8d1a46204c01880590abe16043ff85d721ee20dc356816f085a1362010c10505ae077427884d509ae008497081d30e9e2064a044021865e077408280db0e12142c2f7831703be5604a0480210abe204c018805922661e94413872f043a09120efc3590e12142c08285ef062e07c40f684a105da184c861884d108a199c23b93852266055c0ef824485db157c2c0838921a220dc41f88390e4a1d1c39493310b460004255836485af0ecc0ee80db0e1217bc8ab95d30f2644cc40d8751108a148c4118103260a184c018855f25e50b160d3817103ba003c384850b020a26b4926852309aa135c0e9823b03d312841ac81050bde0c5c0f881ed1bba1844929884d0cce11dc9c2815703bf0b1416b849d1279074e0ee810501b61c2428585ef062e4b843b4874b24ae11e48998827048a0b142d2418982e2003c0c88d692382069c0ee810501b61c242f781890f2621348ab8245260a184c2c1855f03be07a49ab81d30fb21f544d6924d10161ca41c485230a0e12c42d141e987c60f9c6c641df820a17bc3c9915723821c2442693050c26157c11b81d309fa57f20e9d563215a4d5a0c8c10512d20c34180890311c248644a6418983ba041406d8751020206244b4830d120602bc470418983ba036c3a8810102061c2440d852325be142c18b91c11ad202341f2838b032211e425181b50312141c40390bf29de4d5c453419181b617bc0c888452266455c1229357216e44220c8c5ef260a184ca7790b7265105c60d38105111205c4440830d06020c2c43b887910fe21ec10c923f0f261d8c199888a82e322240d38105001e17bc91092b503be213c3d987ad0f621f448998849248648fc48983ad07c6157c0b88877032213c443f9357043242fc85741a7820a069c00781d3047e1814a4d8559005207a418c830d06021c5447688e111aa23642898173043223a49ed86b9075a1c0429684e3090a45c20f4c10503d2003a0d3c1d3001e041443b8889061a0c1c442887f10f208640d393db0d561acc1d691e9112107a630288b483a7041411f800f0c0a526c012801f01f2074c1d78889112a21fc43c816b0a2604142f7821927b648fc38983ad0f2244cc3d387ad108a0bb48e886d70d561acc440861111220c640f485c709c61c0429686d5090a238a1d7c00f03a61b8c3a283af113e1c5400f854f07020dec18c81d5020a036c11f8605293617bc2ac80af243248cc4ad894d0e961d4428987dd109a46d4a1d895312c219d425f87010d72504a3a2c10511f648644a343af83aa041406d874502021d2c8999157075e23ec10c8946875f061c18588cb020a1d3410c895b129222fc1d7474d8e4224323a2c0af121a1c8447d46e383aa041406d870b260651044d080b11206486c48043af8ab207c42a394c72b8d074e00781918c0a041411f8190801f04143b580db0e8a003c1d781d3004a07bc00b86e30e9a1d8446a88db0e1a48ac46f85e12b1d1d860ee81050ec2221c05792330e9e1ec495a89470d7651923b0c4f10ec2488447d474d820a24344ad88ed015e060c0ea923313661d340b6875f10fa0652443c8f7030624223b0c1dd020a02bc3b092328ed71d1400781d310ee225443f8183112213c4180922111011d163a2800f03a6041443b8889112a21e40ec816b043248fc3c9879110361e9c91486d7110e148a3a2c00f03a604143a28999121a23b410c81d5015e48fc90592328e8b041406d800f075e099c3a288e112d2240c38689a08e8b04143b588d511f605ac386878b256a488487391b90f661eb427880ad0ea21f4489987450f6d1dae08282192ba648fc05791332392236a007c00f0dc7099c1d7400f875e074c082800f1112225444092b50f661f4492183ad02e3041418392ff10fe21e495e8890801f0414442800f13320c1c4ad890d04324f6c91f83ad0f224bfc3d391f31365003e08280db03de1c3487380a7001e240c915897d0bc23f22007c1050e1a439c95a87b30ea21edc01887ad22661f44910878b0be2490c902923f23120f94046800f09aa1d12007c38b00b20cbc95a87b50e1a0774285810501b60c5c371847722121f3c3e4800f0fae4d5c0b884ed0ed6229449c4885820a25a4183894711f608649ed923f075a1e4497f87a723e625b23a2d243240a48fc1c593570fb61d0c6ab43af83a60ebc477899d13720414186830712e2257448792b504321d121d7c3af1131074e0e98899244a23bc1d7c1d5133a041411f890f015e48cc3a59133247e08640c8895c83a748940f78025002e03340e98fc9113d074e0128017019a1c7408281f10052007c2aa81ef0b8e1b2c2f083d50a561c8436081d3036e0bec44f83af12fa221446f89671296039c05792b2875f04141d78877111221fc9258880875f04140f780b31daa08644a68947075e255a4d2ca65240229aa4d1c06b232526860579300933f262c0d243af81ba076c059922b075e040436c92490e95266e2f693ba932f03d4016499583ba458a4c9c30d04d926462b782a71fe235c2415c099009a0fcc06885750b6e20aa4c7d4bd29c24b623e3c1d90f8d1dfe251878a8b4f013c98945a58efe161a297c5a70a5e) (q (ReplayFast.packedGroup 6 0x139a3a2c1d113161d1243dc67509821a9a43cc56b03ed038607089a28fe703843f942a981c20aa2335c0e10cd521de07095a490e70384ada44dd81c21372433c0e12b2920be070940290230384ac4409b81c2026a401c0e110051ffe070955a8fab0384a6647a981c2378a3cac0e128ed1dae07094de8c630384318476981c252e23b0c0e121151d3607094ea8e8b038486940eb81c203aa397c0e11a9d1c0607092408dfb038496046f981c24b32379c0e112a91bae07091528dc7038443346dd81c245d236bc0e112891ab607090b88d57038438041d181c20742251cabf09462aea337c41d24f5199e07089a306f5196607081ed0d8e1b342ee91750ab516962b0882f0ca1148e38c84bf2a510d8e29d8537077200241b1451f8c6e321228cd0f300764d0228bc7710a2b1ca49b84513806a4e2a284cacd09462b2a26cca8f09462a3226bc54b0cc911de01a92db228211da23cc23b07da39ba23bc0351ae511d612d822a885b008c11840e181c2381a204c047214d0ece1569100862b42fc3f48d5a85d708dcab142a3857253ca0dfc571054a06fa0e9c47522110736a77800d0869071e2b782a1242506fe61f8344836b0a8c40840e58e7215c4908834481c303840df92a681c303940da81c70896038470141b5836a071e072916f1bf906d62298dae81cb1bcc37585170a2a146436a80e52986339c0118443036a071c71384531b8d071e22a83b2836b1bac37986d501ca14646d191490a2a071c0da8bd0838f06fc37586f30daa03948a485191b46071c28984f1036a2f4a0e3cb0b036b35ec11a8d1e81cb03946618dfd26aa11da072c5c7037e039428985150a3217846f481b516b62d445ac8b5d09aa135c2f68805208a0c0459583150a322d442f6851316b61c2428b8b57039a142437c861124a6211433787a5164e4a2417541b5837e03942f085c70a26145c28485150a32071c27881d9197a32cc66087090bda213c822830118a60c540b581d308124a6c40d81b508f214920e9c5150a3232cc0e9884d0fa235a49028a3104c22fda0e9c5150a3232cc2f687090c21071e07285e10b8e144c28a8519196a32fc66284d509ae17b40e391fd18e9071e28981c70a260c0462a80e517a61784662928d04b62fe20e3c265146506fe26c830f01ca071c0df842d034a032405381d30a3e144c1868abe8a3f039428989d30dfa144c28f80dd27da4c0438382a518762a4c2f0952a8a3f144c28c82a5185d074e28f80e5038e06fc21681a50192145427689d109da145428c8ae5038e06fc21681a5014e03740e984ed0a2a0c3455e451f89b20c3c07281c7037e10b40d280c9014e144c28c851f0a460c341528c108a471c341528c2b2396282a28fc2a5186913662168d4888ff00fc9c5447799a23522216c1a315c103860708577261e3612213c013004605421efc6d308050ece2358db281cb144c0728adb01ca145456c84ed15a90ec6aba8ab4875f44fc56b438b871613ec652438b969613b45a343598aa2150c2f240e581ca37a41ee8daf06b203946f483e526a2347a072d1e501c90d96008933486b3039470b83e31bd1039628a8519227203941ac8dc307de34421acc3e907d634ca199c4b123190bb618d85130e261aec3f942d78cde11fa15dc4af15b50aa630c9534847317742f1898483bf198432c855a83072b9c2558ae282df068486a4157824a0ac40a840298552469a010c8430e5242ca007c87302de003c082831703e200940f681ef002e036c01488f500422494180830d1196248c46b80cd02d6075405782391d9e341c0da815705760b3c4904021803e00942aa854f0642077c38587070e1a24bc549892d0bee489444783110042060c1eb41df864223d40f881ef28821ecc3d687630f4a077c46b8311015e060ca6e8929036e3424975892c83bf23d408280db060e248c8f98929244648ac493402982de041406d800f004a005c1858305061e03340ef82d711aa236410c802928821eb489987a5048647cc36e88e92452059c8f0922b11bd00a618781f10052005c383842711e50b1610c80db0f261ecc16242d7913e0c1445780af02de0c2c182830f004a005c06681df05ae041406d800f047e4acc2e3826d05831c4488a41df85ae041406d831703e207b40f781df1176236c4a380af043208e46838ecf1d9206d41608157059e24c216bc1db03aa236a162c2430db2510211cc10504321e4c3d4821d84861b7491441df91ea0c2c47d416f82de099c0ef88b305be23420efc2c303bd07a61be915083a71c3498041718d721b520b7c16f03a6041444f8219054e05c20efc8b305b222aa0e9c105047e09b418088ae82e307c40f7829b1f4105be14c85590a8e19940b782990a8e15640b88664834f3dbc8448f42832302bc28f4171834e05c43698017020a08fc01281ef04da0c34ac788a30321069e0b888c6832307b410a8071020a21cc46688c70313036c4ca4171aa76007c0f6801709860f7a0b7c00f0e2e1b4c88a40218e321e0420c81bb219e130c25f837c801f041400785ef034e05c406d81890042513c98192210f164ad445e83ef0f661eb43d88751226621243db9157122600c402b85ad047205ba0c4c1dd01b61c242f787e70fba48f43ca8753102621148ab82450206040496f8523260a184c02b803107de16b40b7c55f072a) (ReplayFast.packedGroup 6 0x2fdc8024c45859e0b540f88ae2930751244c149ab93560b646224c8d991a2afa834cabf208b2a3c16c8a9e952f2a1c16c8a96a08700643514e2f825a0742698cf5f08e2417a15dc2bb15a934a669483e907d634c2694ce2f07da34a281ed1dd20a524263b58908893724d424d4933810224cc49a86f9093d14f61f3853ca05b461c5e891951101402e37c8866a0033a747fb839320b512a656284a915ad3fc633a95a69fdf509c53749518bbe1c444a8893b248d36be38881ff04e207b46d74b95972a1aaa7f2c2b5060a0a5a7d5c2f305213ea605f80c50059299e5338a6a9f432994a2c8a6a94cf297c2548a669ef32f143c58b9c9eeb0ab41674f6da79629ba5dbcb9b176e2ecc3bf8bb09e934bbc2228d068dbb09c436e4e659eba415c8298e6520653d0e0cd89249def0cbc77b46bd8c36445493343718dca1bc430d436f86de0dc435e4f3f83021392474c1c511d12cd659a90448acf115c2b34f318382029449b498b931620ba78bc4450aa53c3eadc86a09e13008c6a6484781ce211a782c0c91de33ad46524ed399be442a47ac90511e932a6356814c994f3b8411a8fa292ab1bac4aa4b4d871632a465384f516990e2eadd838a9d9f08d47da4ec9871e382a33ec67d0b253ab67de82351e1110fe21f81549d2f15d49a44e8b9e0608d47dd4e85806a4bc272bc6ed0dfe186a713c6e7243d385e02194229c0f1a8498886a69bfb15946fe4e038d5a50f26fec035278d37a68108ffb070a41826f1c541216100a601980289bbb0a9c7184dd9a5b2132a6e3c2371cc1370e11d8eea937308ac4dc809a9b673e1c5414daf841e36926d4cad1152e0b745594da58bb6177c49d8c649b3719d40b24d8f83fe09c4365892c821b2b7c6ec8ab4820f04340834d85854a0a9c7b24d7b95c60b4a6b9c04f291935ae04f93ce9abb0bbc14885511ac929ce5388a731501356e011822a9a9f027c118443da61a10f49654107820e1ab449946c3948604e453846bf8c62199217dc2fb0d7e1b0a6a4cb0b1ef134ce2dc86d3130a1b443514d2781321712691c68112e934263778d08936726cc04d4d1f8d223ff234fc9850d3d34463888cd30d55163e2c786a10cee0842539c2db14e50bde2e082f69a1317145714d078d8a4f7217fc09705fe08aa681c71b10f533a62f185dd15c5339e86a8097060608aa4dcc01b1371334e3f9837d0cf2254217bc2f7045933463b59170998b0f0c3c04cc3861e33062f080d2997f56cc5774cbda83a436265acf0b0d223c3a659c0af164921f638d887c996303841be4cab8c62199429f8682994b07840d24c978dba1d82642c3d3225131d6a05844098e3176c38885df0d96319657186aa98ab01d41884c5385de3e1a61dcc3b074931062a59170987f3ab4805839320f130ee1d584c1292d30be387874c97f331cc63284ef18e92fde236888097a322042389186972b491c33e855a96ef11c47874b5da9aa133a251c4a315712d662378efc96af0064a0a46c38d86156a5a5d0650d224182595c76b164f1be48b84b0b88ce11a4231900e95e71fcc1bd4ae595ca3d1472b83871ea52b965728393070a392a572ce49071a3cea571c67f0cf6156a35ec6bd09d306042744ae1891245da565c551052d16fe2df86aa946342a435249ed908635c24eecf7d201527167758ee1070a3bfa4dfc6830d5526f62dc855a93770a9c35449b9804605924dbc6fd033e06644aa49b585ea0c424d9c2f503a126c636586d10d5526ae62082db18c523d647a81d0892b01ac24a49a9807a24c20a1cda50285269e49a929293473ea47db499da7ea4f2473e83851d15266635a855a932b2614350497d816a02cc4ee49718f0253848a8496d874a122c1d549698bb244a24b3c0a11a9925860ff82710e020b24439855a92bb07fc13881d1126e1d824adc6ef0dca1a82246c48d059a05924abc38d278d25560b281d092a70aac718494d8d22251e48592390a5d25162c08930927b261436b4939809a0fdc06849318ac63c5a497c79501a124b636e821092533f8c35285731309249e092802c924b044408481d09247273c4e281391381248649d86d492332e545bb8b7905ba2a4a487c9ef13da0b744fd48f791ee1dda486c18109cd22ce0e281bd0349227644e88b292131af42714903823223ee15c8cd291ef00e43ac8747274523d6094816491e74d740fa48efa9162c0a474c6f509d1238e38e84cc885315bc21448e1a17e1fa4a77800d0861237e49a849891b7542425b48d9807608ec8348c3c8a3308ec28c48d7a0b20a847ea48d58e020a4a468c8d11de608d47d548d1846e08ec76948258b7e0f62270c4e112311d5635e84e88acf046c0c68039062a1d540a1453d811a14620e6c5670b560cbc2698621104a14f43eb87ed03990f1e0c083c70149232e152829b1e61231e7ae829f1fa9125624a9278917f02841eb47dfa3ea1f7a075c0eb28d522f64b58114917717bc63848b589562bca457c3990e6d22ae17790fa868b15c41a248a792b203ce0798258914b091cacb48a3853a0a8a44fc06900ca074244cc3931c61224602c838d112122562b090a2912300cc03b488b82260742444d2d90889221e0cb81d0910b126c0ae8150910322044428f6d08d63cfa442c45308aa3d22440d3671ef121fe2fb8781083a50a243ec6770d410f4e1ea83d30b7e)))) (q (q (ReplayFast.packedGroup 6 0x1baa86fd0df27a141c600a93f8a017121c242900aa057265c20f502786360a3a25acadb096a2b7a24dcd8326fe126a662c02d132e33125ffc58d24bd0a0e141909a8543188c1508bf297eb16249ac4bf3a6a607da5f3c1bb219d2f8e79e8f610726393a4c5cbe317ce2fd40138bf28a4b076429241498292262a308c7030c212376347864c85af0b5c5ff44f3a05243649ba438b871613cc46e5013a2e64cec2a58754a01f120c222500da90640341c783951ce540367fc83911d3d1a662ce86989fff10441d24c6b98d61aaa4cbc0f1132d3c26984864e80cb019420f4ec9a0c63ff41c98ea29ceb0774aed4e6d9c5e200a731ce6d23c519f61b9867c98e711048b88f09281531ae36e8602881f31cc5f48c47081e31aa63dd03707263a32633cff9209a1164831432b86560cc47f94af595ea13e42768c6698d3120c8f34c25963e308c27b8c32969b1ae4ae54af98ae215bc2b290128a8b1dac8b94497892e151255ece631cea115473f4877986613bc6114497892e2af42358876957b125c813900c95773b2461284ed184d23761c588dd16991516aeb8545201e11348384a95952a2a9455e802715752bd663d8c68953f2a7c57c8aad004e2bd2279cb4d09e613fc5b248a78506229a764c4f909e630e270ec3fb082255aa586c12f2055200618b8800960b1bbc37b86fb172927e66d58ec91bfd22fe2db88be90ef11547ff47858b6e387443b87848b83353477a442d833a24ba17cc5c105f210b440149e393c62c144fc478f80ae160c3c749f993f202c458652598d261a5c78c4439a58e10e42ad46c5a6961b147404b93974e2e4c5eb525780b24b42925cde11b55492611b8f28a48b3f247bc52418baa43f687e88789947328c3b9523d802a4f1259dd42913652c1e5838b3aa47319d49fd40298d221584014523595e22ae416f8a8a960f25f4583522ba09e116c7b1522395e22ae416e8a9ca43f121426e521b95be29e455a8a4d0e0e036c4d05213898e2bcc24f50458f164112908c01d01f238ba8d2c67323492a5e54b8ab2a4171b24335520984d2003c2f985f516ad481e15c8edaa1c3441ca2a81029d5f16b48704a5b956651fc56842db94b629bc16d8a589ca7394c2388eae96ef2ddc7605205815e291a901c09d07ad330e1348cc29e6307247985201813a0742582c78b16092c065478b01157d278e05980b513c61e2c4ed51fb8d760c42582cb05016227ba580c2df160147e60ea89d2a3eb2b4c9028a78a3e72b5456d84b115bd1e3e3c785a0a1c315ac87081fca3e30d5c00a8866a3cf1dac22051e580da260a8c7c01106f914262848ac89787415c77d83ef20a52e6654984b1151d2d1e9a281f8961300748c7442193e62f045848bc3177e2df45cc81d523f50b96172842103f5289e51380b501662782513cb47015e289a249c493164d46cea7091b2995732ac35551dd81ba26828e5c5ad20f94726631878b193908a61148258a18f180486380f728ad402e80581d0a373068c06951b595c60b528d9d2d906ee4a4c2c682d4a3573664a228258a34f1344ac551938c02464a8d2c67506f946761688495059d466e82b82371f65465677d82351f65464e07b8258a3231aac3f98682a31f006c0c2889ea31b0044a91488991124d2a699c1ef1a65461ea1e8d8302460484492928a84a70c9c19282f719e6517c12986ab059a26ca32ace2f052d193e32a85330c9d45d62588ab8a2df15cc1ac8664a2d7025c8b1c24b28e1448e4b788c4a11319d47f150798bde52222dfce2f0529137e2df83d509be10540e84e1392de10626a4ceff070a3baa228c3ed1c25069e84481a708c658120d3d08908a2069a585cd49161541be7e78fcb070a3f62785cf0b047641e277ad06f1dea448a4c3c67500ea1c3c4c386aa91bb23745ad51619dfe08ec830447f88fe3d8a8aac56f2101454e09c8a4ca29f420411d8f18875f0ebc56d411f823e00ec66b51498d9a1b1c63251418696107277ac3eb1de90dae1b583c10ab544fe0d1953ea27b06840cd81d09a131bdc684502d852a514c3d44e2f825238ba802c6fb0dda1a9a440d02d110211bc80251398e32560a805c4e1201544de38786a09287250c3525135a8a618c22dfc5bb0b7d44b641292670e99448e77083e51fd943a67fc90e9206d443e86e93590bfa2312884c65d0dad441618e867710e541ee83d9596a2033bec81983e520a53aee0218ebaa1ef1c3c4ca4a678bde215a03dc07b14cd319618e8c64a1eb4b0c4b450e987c23bfa873c67712bd434e1e0837ea0f74b0c2ec4f71a0123dc4238907a9d7700ec01f8ebaa193107c83ac6f70de2190c4b7502788a641aa803d075200e0e1481350b992de107a85bc6f1083d42be2b986cd10e61792856c07513611236034848c8cb3178c32c402988ba00a26fec38d1bf9269ea0d89a685d715ac175460d8c1a003a0dac471036925de34089769f5718fc7d550a382b647c2199c7050665427e02192daa13b150c223509b810601fc042800f005942162ef85db04d2003c2ad46dd83fe1b7283ec23b27811e1e197878692bf51244af447f8b0611fa4b4c3db12d13d0684290569a93117c6a44b0b9e822c2c83e4f41a00e40342378f409a9311946a45095920a0ad23cdd38f0f3653ca845c2d3289224da6bdcd7b03da0b3a837d0351dfa0f847fb500588ae) (ReplayFast.packedGroup 6 0x546cd413d8c4204f2a26d44d0ee607f2a54c573133219aaa52c7df274a4032a4dc3f123dd26662da8998a92f04940f888bd033e429aa4ac00b286d522e2bb8ddaa90b24448145483854a0512881d10311f152061c88e30a3bf00ec1538bbf0a76477a6bfc56f006a35fa881d10300f151fe1558d60a8ef0124031839b010d51c62ba83f10bc951962ba930ea8c3570416845178aca4d341c68516a8b315941c68059273d4b6e96d8914a8af19dc89b47418e82355a3abc757027d222e085888aa8ab0fcc86b544d9076558a956d3b10a7134365ca93c8927f1aac335926f127d2bf62509555165929c68068a96916b29c453a82df150113be27788b515f930564788100982700b410682969803305c60092ad182a34346094b478ad62d1a5cdcb9b05be2eea4cfc00f002a00749be899ea31f0d3c1a8853f231d24862a4854124de2482a21c65f09955106104826ca87f09b4a1ec24d042950ee4ac826c964f2c9c0e8535fa0e249ca9a9c95b0da94cc68d98d04977300ec9af93b493e32ebc5cd89f1111a2ee25dfc56f054e4d4c0fd4749a6621d24ab149f793ee2efa863d35916352d9e24981d0969f2d9c5a74d4fa18e09b20bcc1c302f2353aa16d3eb1add4a9687192ef254950a6a9c834ea4db49b442f53f3842645025f3d3f317cd44260ff827103da44226cdc74d1b35050e3118119028544369d8821497cf12f41b4910d17ce107a9f9c3690dd21bdc25e93f2a84f16dcae45423845e224a971c5830399410e93692e29d8f16b41124eb99d7208dc763491395d2244a735c70f047217748214bf38ade2fca66bc7751086194498386211fa52e3e15c8cd685b70a6416d4b6f971e490c5b740b7807639ac05b541d9ff63fb41f18ff6a8370fa4af0541388da0fa4072539f806a4e7a4a8ca25015e2d12035c48b00d501969ba8065042119f633e8950a82303248c354038bde213a9fec4f118654fee2f285b722450bb617693f8a0ef41dc1fe527b812e49ea752cea51dfd4fe61bd84bd06fd4f1636886cb0bba2e5283bd5971f913a969e290608b1316247524d599ab241da9fad06504763c0a035c06b02c94fc682e823b1df9332e1c68eea96cf2d9c6654b27890e2c9a102c58304094f960b888250da94f7611d8f96a79f112c23090509e2f3c5c15a4d4f9a9e09629e5c86f17593a562b58e9518794f263f9837ca78f0e2c9dd53c5887e40da9e0c44505694ef6abe8f86a777416c74e8eab2039317603682149887317462182dd19254e8e22a904ca71f08dc7d8538583da01b40165379a0423a847559060a6cf08dc7dd535d8aee550a64dc6d126ad3186630878b19354d5e0ff827110e64be636886cb1362093c63544d78a7e135a5e9cbd30f162e823b2c4fb0ec949fe60f8c0b183a247458c48d191a239041c18ed089c71b2c2715155a05209648c99480a04f0974acb4b1ba0520852565c2ef1596509227bd27f09ee2c6a1d1d06120c641347b083a31f6d31ce2ba8d988f8f17bc3e34c3983f610ec8aa4ba5a0c208dc7db44f7a5f213dc61c4b678a362d9c5a748f191e2409c55f4b9798e6398a5c4c3691c25009e5d18b89174a009c5cb53559e060aac75f502783ba272246ad02711a910b6069804b085913961e984e4a68b48f4a1e53418ed6464299dc67f0ffd4cd6008801d06d937466e88a4895372a6c55b531390e631aa986c019130a1ffa984c6dd04214bf61cc841aa5f349fc5914d6d8d2e35b2956d2ad182d4b6e0a8931325b54bce0a78880a4ef027485c52398236115c1ae4da58aca52942d14bf984260eaa5fbd01d1d3a557482d4bd1863a2fe2075c0eb06c907361f181cc834f12840d3453d97ee2f4221fc23b0a7903d607a927682ff05fc21f467d8bfa19f2114c719247103be077822884af16f412b492783e2249a4dec1ef137923360078269119925e6007826912f12c2e58595bc99a71b9c6694c8587b6321221ec543087925c61c0897097f31c446d2495d83da25720e6c455039925860f8896097a30cec5e84bf786762fda57acaf517f14bc62f485eb10414a569ba83a8a0570db46625013a3a61ae494a8d6e914f404c2a1917286db0db48154285850a229a479c03b11e54bb61058258a5d34f0c973c1c925894b8e8b186aaa5b7048424f52d79f0e1322798cf3105a54b364cb878093ef02c44fb5201a6fa034c1838296a28345048c94c35840e09b2614c0af16f9309e05989d884af095ca144abb84a209b245fc8bf240255b243bcabb10ee30d25edcbdb16fa309c61489ad140d4b061038a82a57b081c96c4b9997322a2a7f4c2131fd122563488894960b1b9c58252b39af62a0a956c1dd14054a9e94f8a9299972dac27b8ccaa53f52dc94dc6930d2e418a73cc57507552d9e27e84ef16cd347e68f8ff8957b2af473c4ae395c625ea949c2d1059e1b9c9f8528d841e0852945c3a525134dd410a4cad9c5e0a3a484c419195a106a474c54b11d2242293fcb1b09de13f459052798f02106c2fe837c9ab3356423784551eb549ae1ab86dd2859283e4ec84fd141d3eae7d59473192d49a64b78780a4c74f340d2525f807e00ec75f50779ab2412c22e8f5e9a6b40d47da905f1a6a3d7a6accf651ab24142833cf6f20ee11748335013a67605ec80948858cf2221246fc12711bd4976829905908aa412292dc19f0332)) (q (ReplayFast.packedGroup 6 0xe1c86d431386260c5c5f446f5807615ac3a446ed809e012c2014661a0d60eea24ec62108ba046c6904451944e27dc520431fa49e0e92138c8f90eea210c152869108de193a0e5c6911ec906f60de81cb04e207fc37a86ed042a0124992948d0da90c763ba884302790c6e04685ab22950c66aa18543262904fe0c6813e844f2a6c57341bd9a2e33ac0e5839f037a1bb437d8e07093906f637681cb037a433c1cf8de4839f089c6e841cb9c16072c0de831f0636073c2288b3b063a1bec18c8d77046a062c3954451863609c40ff82151b560a640e78451007a160c6b68dff1bc2442c3b787970cc203941c283810df6062c1598dab099635146e6845b090637e2330c2991b5603946f083810dda2d7467286611b020ad2330ce19008e1982672c6ed23b63392459c56325050c6e18d831f063a0c645418dd3039e029c459842704560c449128dab0da634a480284a107be4912459c31b063222cc18841cf839e346aa51c1190275164e31a9314839f164c0e749298ae624a44a7866aa8bb09648c991b0a897120c89553838d221fc2923c4c1075145b64cb841aa1e30f9c878465186861eec39487bf1086194429b916ca0d7134422348d3a48e234c237845720d54d6e39084cea49349247b1533984ca0c4296bc5ef04894ace2c083890b4549de987853f26b5425e77f83ef20b50d9e3b787750e4a210c1b38537212d11ee157847aa4eb0adc108522ba06e0f8c82d43c7804a0f1a083c593020d10f62a8843c81df00940774e238662388a0e2c1c3038925fe2b4897e885b158ca51436d8b2610b200fc01f06d90be637282f8892706e4249510f810a443a90fc71302e1484e07894d0a3f307648fc51878b7246a204fc269013d452602580cd110f06742c98886a1bf34e490944df8dee137a850c33b21bd334e37d8cd2850b07c41424f31a8923cc224dd53f0935404e90f8cd08d7f0fb491545598aee1afa1e3c01b078d10f62ac843c86db00441b642a18ade0a8246ec56111b90be637882f8892707242494e518b26461a70ec573229134ce00c885e990f2c342004bed809e42821e8d24b16f50bb61eb927707a101be369806e844f07540eb89c880df178c2dc81ef21ee54c403785e30b7207bc1138b050995089e04f87210e2601bc5f6826d2672092c355406f8d9616e403794c30459045622a8e5080df1c4c2f1933900de0fc4acb83a50fe626f408a824b0ed504562f1871300de0fc41d283f501464bac0db87212a62130c2dc81ef02aa38746328305150501be390809f04da54c404f82ed07f60e641a492eb037606e439081ef044e0454016944100dd0456a98901325d606e40db8713097a489499c8115029e0bbc099824b23cd0bb691292b9012e51d49d0841d05da0e925f6c6bb03cb534c8888bed1add045601183051add027e08a809f0102021493a80c10146527204fc09f04ba0c14917409f84ba04542f192b90f5e027c2dc8265284a34cc95941158b72045418094b4822b04542dc825d0459045604f86d3022a38cc35280851d2e0974109959725ae1f7ca529359118a4b6403a8a82822b027c36985b91b3239e42ba900d2352321c08a81e50d4a085443292d7860a296a643c25d2571027e12e8c87010a322464385b9045e027c369802326721c3ca2b94e928ba222a643cc870b7208bc917801b26721aec368892d0429322690a84ce990f485436992b9245e0c041829457042a083cacb8c870aea178c77a83b0990f16e40f7855b05124b5a59dc5b926722cea5f6c013293926fe38984bd137d287e1328a1f0b8e0c34583825b04ce2fb464483350e42321a9bbc5b30c054d9eae290b0a63338fc11a8e609d9f3b3c77e520fa6ce4192631c035007e393a62fc3951d191c1663187050e0e317a631cc9d0e1a318a60ac1dd241e305298bc02f019a421a5e2c5650ae23fe2194cb9d16e60ca45e2524b940a02bc58c524791a6419a8bdd1672b5a17128aac045021e5472820c2b527d64d2a34ac695225d34fe1ac937d1a7e034a74ac5ab07ce3a5272bc29b1fb9389602c93832651332e71f8ccb1dfd19f6134800f0cf936561888319136121ce7c3896125b118ce2b9806d0b220df4244837b26ee07b434e88730ab618cc31b92470c02244266ed0292326512c8aa4cc38de24b4c9334b8f87263a624fcd17705a1057e0af82ce93571e0cad046ff8dce1bbc37b893e8cc309c49bf814f029a0a6408b86611fba0a8c7124661808609c422c8b8f1b29164e2c98cdd1bc912760e586fb1bfe2cb494e839b0939164e72b82690b2652f4661831d06322a0a2c9c27103fe164c10a80850da64c622c9c27103fe1bfc37d804b135637fc10a810f250a44fc8389317010e054403183650b2648c426384cf2082198421c917a935709c40ff821509424d744fc935d13560f6ca9949aba4960c7418c9005135527e625089f8a50b012ca9250e7a1ce55da672d231262d14ce1ca85370a66339213ac6af04ea4a12799c2a505363cb42268f32a99b106412b841aa987091c10a54bf9e96117481154bd8df6579c98b41c5838207144d9479b89a61e6a609c08507551956717865518260b1c3ca5497855a525a9fdc26927f552e61ed90a89aeb00ec11a8d74a8e316dca3854b783ae2972a5ac261045952ce27c885681df156c4ac80ee9b371bdc37786e70022) (q (ReplayFast.packedGroup 6 0x54c45a6893f042a2e1e127826c969b01bca9882550da61c8432f94432ab255a23c3c6dd2612156c4ac85c484af04cc1aa425580de0954988953084ab54c410a806f0f0e095c12a8fa50026028c97e922c8f0f1c4c03786c90dba1b4c0999215244a18c48bf8dab0d6b0d2486a83fe831744441ff415d80de04cc91694c70cc901be5d08133242a1c84389852b037605741f886d51abe0c14888806f1baa37249ff406f82ba0fc46af922500de1c4c29581bb0316107c9f28d831ab1057603787130a5606ec0dc818b0266149c9878ba1242a003c912872102ba013c9a283052a8631dc1ff8dc920ce531c2ee8d7b04da0d342ad861d0d6a44d478146b58d6a44d47218f11006a1ade3488bbe8d6b115489a8ef882bb01bc6ac818a80df1c4c0ae85e107e21b040c586b5088e149c221848312122e1c11f84bd0266550c5d08473261e0fdc14c85e100de489435b92250e2614ac0db81bb0bc201bc0529215262e3d942b781fb0ede1c947278f6126523d2a35ac71302ba17841f886c10a4e04cc00a90b1097a110429581bb25fa2e1c11f861d1c161bdc093818b02661c4c293930f244a0fc41fb85e100de1ad435bc6b716b23c0a35bc6b71482063469a46b7846a3b3c2378fba8d6b04cc3898527261e0fc429581bb07ee1784037839925fa3d942b78ebf1ec23d5c7949357264208d43c3415d82664854007871302e21b546af86b70d6a2d34433801502ba42c425e91829d2347ec36a48d39ece234c7488f64a26b1cac86fd20527013dce11d8eb89873442c61c4ec18ade050a4bdcf7304763b020c5cba112f6437c8c2818aa1bf25ec5d09215001e436e11c818a92f725ec91150678bba485403782311cab0e7c9d84c69869a09b24bdc13317421c4c29581b912f62e84389852b037204cc90a8c689b93518c447497b8daa461435b897a98d3003c2ee8ae29843492c605ca05181630849f68c1a85f73194635858b1f4a256414482fa974304cc3898527261e1c4c390922506221aec36a83f1242a1784136841d0a5606ec0db85dd0266003c03794dd069a156c31d8b91a00a08521a6c5ff25d904568ae8f65022a3952099c5e30e2615dc36a83710d7646141a68347242a003c9128721062204cc61a910d12e927be974826c82671c842f185770e261b5435d9225062237246af918502e20d341a385430a7e485400785270a5606dc0dc81bb0316132c5d083ff172204cc4f78e811ab12e8691e8fe497230ffc8888fc893df2e445ea82dd1741209652081d703aa27ba099c825083e31a41ba813319892096412801b00460dec433849e9ecf234c8338f6508aa3d9a6e4d225069a178c2bb8c770e261b5435d91850a821c8490a934526a6360c118908b2ad130de9a180351b9130465058c3718224fb461550cfab22175274bc39f1d2d26fe76583ed1f2d06f60de89be925306f449446ff837a1bfa305c1bd0c1532a60de8ca88cab06f432a467d837a19f2857c1bd24b52d9e0de8b66927f06f449f4d0d837a3432445c1bd111542b60de94a884a706f412950a7837a5042821c1bd208541ae0de93c4a05b06f48f84fab837a3eaa809c1bd2791380e0de8e02a01706f49895005837a4be2655c1bd195532b60de8cac9e8706f49a049b9837a26e2638c1bd18e122fe0de88be9cdb06f48054545837a15120a4c1bd029131ae0de8c6a98d306f46344e37837a39b2717c1bd202538660de920a9c1706f48f34dff837a437a497c1bd125d0be60de82f8892706f424944df837a137a2acc1bd0ab137e60de919099a306f466845bf837a16fa584c1bd161137960de8e2e930f06f44c34dd7837a44f26e9c1bd226937460de90ae936306f44d84dcd837a42b2499c1bd12652e560de8b94936706f44d948f5837a23d24aac1bd12a936de0de8f42996306f465849b7837a26da688c1bd1a212bce0de8af2992f06f464b493d837a24f244fc1bd113d03ae0de80ea924b06f44924745837a1d12333c1bd0ccd19660de865881c306f407047f3837a1fca154c1bd055119ae0de866a89bb06f426e4867837a219a417c1bd105d20460de8810813706f404d4803837a200a6cac1bd2a1d1f560de87d48f5306f43d44795837a1e523b5c1bd0ed518c60de86308ed306f43b44761837a1d8264fc1bd1bad1cbe0de872e8e0306f438046fd837a1bf237cc1bd0df11bce0de86f28dd706f437546e3837a1b8a36bc1bd0dad25060de89408d5b06f435646ab837a1aaa0e8c1bd03a12cae0de8b2a923b05b448e4c03872a4fba593c1bd164d2ebe1d48dda85630ac48534b71975e383c5b84bd997762d146278c9f144a48645f8474988da1d225c3c1bd28a61daa5c0ca6f0b3a29b25bfc29b054a3cda0d8ca9316f62e1c5bf81b117012ed60de902d004648425d9ca0518422c64601921917b1288611c8d9494272ec45d98db7176927fe5108a13267a27fa594cb1116524cf459e492d837a0a44a4986bb003a1aac4ac892c9b57376c1ff4d81871e56c26bbc1bd0f8a03e44084d45815e4b82694c1d71569348632d86630ab5346e54482d91531345e6c29333119533ae0c38ad522a62a2225ac4b515890dae1b5926899cb11942338f6497d3027c0694b3ba6ea43648bb41e9870207a2573d41b20720f7482e4a9ba586565ca664a2787e6546a4fbc2371c6d1d262358f648df7) (ReplayFast.packedGroup 6 0xbc6d685772b1a050a0d9cced072a38320a9c6d31c29050e0a98d1d005e36b46a381431c0a06340d9954d1a3a38140c681b30a22143c12a836f16a60f8625e953086df3474702818d005e143c5f391bf1692379c1f795311c2a4beca73947084ab06342858a50836700bc2bb85110a1a143c28581b3069201bc5aa88ed16ca2d841df836f250d06ce288850d0a162cf45a18d971681050e0c38d1d1a8e00e40178511036638049888ced1c0a0f8497d8dcf1c1a050c3e787cb04aa1de4405934d016614021f0c3db0a02201c40790bf0ef20f8421bcc3d1c290ac602c8d8a8367381425092ab1a8e118c2858aec82a7347401781531b5a3c8c9ae92f707b60e646768e0d1c0200c470282b1029e061c2808807101e42fc3bc83e103663852158c50f0a160a6488587770d2e1ff425d41539b9e00bc286850b1b5a3c8c1ed8e0d06be1f2c3f6880b1c0a0acc0a981870a09054e027802f0a1a143c5f682b102a637ec6c98117086d1406286850b0a09050e1af814319f10d9e1c7856306850d863eb9506828714442878360805f00bc70a8e050ad2050c6d683e92a2a202c3df8344828738142b4802f1c2a386c0a18d1d0a22143c026864b1a8e1a7c1a882ab1c1a1404700957b073233b46e7951900b20d9a280c5010ca2373c1cd8cec8d3f0f6c1f9952f1bcd1946347850f0a160e5425b87fb0ff220c442a90b28c97050c1f58d1c8ad3386c0a18d1d08de351c1f5c1a31ca1050e70d802f1c2a38141f7823b0286351c23783bd831a38e415588f682870ef470083eb1b5a192c6fd81431b9e0c661cc8318877b192c6fd8461077a203c405880d0ef220f442c90f310e22bac14c8d791156364a0a1c64b1bf614440a18e0d0ad233b2325ce0507de1faa2d8c69123bd050e09383ef0a1a142ca8b9273030e0a64282814321e515a666781b28a630234288850d07ca53fc36d45018a1e142c1c4868f11b60d7a1dec3ef2a2906ce11d934c835b06cc2b4402f9c3600bc0d68dad0a0234720d6c1ad070200bc70d83bd073e0e6468e8e0d19da373c1af87cf0f921de43eb83e1274e54646a343e187b60fc4a828de6877b06b40178e1b0a1a142c68e8e01077a0f6c1f883491bce3814a8284610fb21fb440595110db6140c6fd95131a8d0ef6700802f1a3a06b470d83e11bce02342d8869307021444286850f0a1612dc3fb87f9217e21541de85310a76192a2d8c469274e351a1f0ce01005e34742ba8e1b0a1616dca3882690e22003c706869f0d1e54c45eb8caf016628f20d6c6511b5a16c470d856d0dc206b41f047bb870a3832370c02f1a3916c62d88de68db7143428583e52a0519be3df818d2a7919462d8802f1c3615d468e8de71c0a143428583e52a0a1f6440595431a8e11bca8145b1805e386c68e8501293636b2280ce0507d7143428588ff07d611ac3de43e187c254143e9939687bb15b432841b59a3a38141f58dac836743e41af41438ef2203a017c143005e386c9a88dad1c1a043c6768ed70726351c516895282874d446f38dad1c36050c0d6c46b1c09050e3378d790b621f644058e050a1a142c1ee8500805f1f6c33780a70b8e386c286850b005e06b40a180d307b635e47028de708d616c4a7e8500835b029c2e3814329f636b20a1c6e10a1a06b40d986db0a16489497f8cc9228628da017c7db0cde386c2db882b1b464554a37951d07ea179400a802f06b2034c2ae830d030e48941369193040e48047f281b51b76538c69e8d8908de050a0dace1b145a28cc3dd8d55036a367a519ce1b0a1638b466c8ce1266e305a3ddc39310d21efc3dd88430e521a448594a2d88d611c46a84939870a0d7a3edd3511b5a38343378d791c36010c49c8a2d1bce16c43ed8779121528b613483f52462034a49ccdad04d2386c28589391c0a11ac5194939814e097c0d981ad02021d2c8998dad0c3218140218e1b1c1a1584370850b054e1a4466f86a90b06373c6b1858500da163c5fd466fa572097c70d85c7014e027c5168be9012e24e42dc8dad235219bc8aa946f19da351c2388e0d055622625f4c6e10a2206b40d986db0a1628bc8a18cba945b4ae404f80a70b8e1b84288850d035a06cc36d8e4317d20fd420e8d0b145a450c65c4e4384be4ae25f4d22517d1342e8e994d28ad315a4685427985720a6c13c40a59d6a029248dc3af123647ca4dfc9bf1f05382e6e8913695d711840e3444195d611026f5d22b20c137261b890fe9b574b0c1364d35a2a205047f04cdf8d22337c48548bf90de22fc77a4d33807e50cc0fe4ba19e760e247a24a9d9e66231a3c3c23f0be51ad65d783a68beb17b48fe45f384ba29ea2ddca9d05b22a2a23ecb57127910ce24381d084af4af491142559a6e01646f5415d853e3ac2099c56b086501be0378133242a003c912871304aa178429581b704ae0d24a639115111e0e5ca17815d02aa11f435a425784aa01bc389922d00261784a4583ff0a5606dc0999215001e223c1b886bd0bea17cc1cb81551a6650ba12ac06f0266489438992150d921b4c12a825706924bac29381b703724c440ae865b055e1e1c10a86d307fe196c3898527298e1b2490a800f0e421b742ad85bb186a06f23c3c00f07e64e8410a8787169b3424169415d80de4894390815d22ca0c4212bc06f291601bc3648133242a003c390871304ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf62281c30d060e4ebc31b830f24c606ecae68295004603e41e99111052210c4164825904da1b3c88a43d38c6e07c499592670aee25ba128c25107a62aea07cc637061e0c1c148829502b6007401186cf061a140c6eb850b08620b541278abb222a03e2285c3070c6e0c3c14a80230522056c2818dd70a0a4df40f88d090aee0fe2282c2490455140e31b830f01364944183830f061a026c31b8295002a42a4251d12907610f4e2fb80f8836b036c60a409b8da6026a0b2c269001e253a04dc09b0dee06d4ad340e1a1520054895409b886219d438786c90e9a197c0b281b5060e0c3432e9225030e389c251819f033249543e28427013644440708fc907a626941ed8efb20ae1bd47d9409b8cea22c4417898503921714124809a81c306640cf86750972104c07089b6897355146d544a3860e197c38786c90e9a05940da830d244a12e42518efb1786411428191f716f1128e25c86c90e1e197c21886750e9a0c3491284a320d22a343bf85ba89731b24387865f0e9a0c1c68b43c1875629c20b2c6c9060e0c3432b865d0cbe1c3c91280a7034612e411f83df020a10c43a689850cea19cc033825d02ca084c07790ef258e51ec68b8c11180213648224165861a1c3c32f86c90cba195c25c83df00ce06d412e83070e9a4ccc2188675047e04144c2819b0342068c0538215298650f444f85c51bae059484183ab133e12541e0854d1196302a25cc19b03421b2438784b90e9a019c64b8f55132512e618686570cba141400784b88a0b06840d180a7036a0c1c18686570cbe489406280bf019204246db810f0b7e19741ab900d07561414082897311fa25e44a4878912c5141632f8935150e142446341b58d920c1c32b865d0cbe1c3c34d866b24120f7c4c981b503c2031405f8109021e066c2df82152116325a1efc23f020a25620dac3070d9219ac26e92090cbe264c0f085010a0a22c44c081b507be169c66183fe836b3c8ca3c9129036a2982282c6c90cd648244c98307061a4894652817b0a0a04145f5931110de100c48089891296245c4b245058d9219ac904899302eb32940ba8ef08a07411455a4501802645e226ec24b28bd12ee4ac84b9929e09b225bd4c319e500be017880088cf00bc929444d805e430a225c02f0e6510de017882688631b3c36486aa87af3e8443d89a4879b134c867436f924e422a1b3c5dd0da206640cf86cb18d633a464b43618e1e4d4a1afcb8316f90bb602f92a285b31fbc9d9407b894201ec7b64255973a0b645c641b5829e068c7e441b3829e48941868db3099106b625086a5253905fe30b85df04d2003c2db89b1130a1b2c5ca8c710da6097c0d687f31e864dd46fc8e6303660f340bf821521364d620d9c5b722420f5c009801b06ae404c10a839d29f2125c596903d15a906b64d885b7035a18e4731841f0386055490141ad84d2003c2db85df0d9631c44d881ad04be099c5ca86d305da2e5c909841f038606ec0aa854519a2267c15a9422835b26145ca870117fe111448284e705d90586134800f18e2186a0a9c9a1035e35f2033c0410e2e09a400786570cba253c30d404184d2003c01ec03d0cae176c3638928807b256c15486710ce64212017c1531b9e019c0208e011c1a00f46d683931c0a00bc6fd816108a606cc6a3402f8082380401e8dad005e164ca258d47022e11b49b9411b854a046c22b9322807b00f4017804d020f0e64916406799da0104700803d008a38340338153005e373c1ce8063020e351c47c876f0fd206b46fd848328964374095812f1b2a021a083c03d254644fc94280bf020d019e017806719da4c446d6416188b645a443440679c020106706806702c2119c020850f0a160e3c817836682c305846d64197846e4d320b0c067007a00bc287850b0aee0134702846304aa0e0425c87f706ae4d4484190bf07b63854a838de680cf351c0338197007a06740b0804b005e1434287937f1b5a4bdc9d48f2307e633b47028de71c2a37ec0a783db0896238470682990ede4d0a0cbc06702c200f402584a1005e065c9bf8dad0aee4d748418529198e44fc8c68f3e832f068c01e416182a6373a033c1b51a8e00f40258067032e06749bf4067807a00bc31a917302c2003c093804b02a6024c01680671b9d065e01e802f0c6a45cc0b08197038202548a44197807a00bc31a9173009612845b381a309350586093804b26fe44fc0cb819d1f5225ac0b081d0836b38341c7850f0a1637ec226909f0f7e1fec34b84b68367158c01b83430f721fa401e850d0a1e226414c8dfb0862045c0a54153836a36b43dd81b30e4a1ee40da8dad267e00bc1af8152836706d40d98dac86bf0fa470241b5836a095601785771bb600f20dac03d009a00bc2bb83811c1a0d7c9a890a921061f2470a83db06c2379a0d9c9391c1906b622d9500828719d434e84dd093d00f601781531c0a050c01e8d47005e06cc22f84531c0237ec31a93151b9e06b470641b382860cec70281b5007a351c68e802f0a1a142c43587bf1016140c0c38df4807b34740a1803d0a1a142c0d98e1507da3814236866f10c506b668e8143007a0e140d641b38da600ba0a1cd1d005e050c1c08dad26ba15dc12a8d471c1a4c948588ced036600541c68e011b9e512c6fd8e0508ae06341ed850d0a1614c42818de7101e0fc43bc843684ab) (ReplayFast.packedGroup 6 0x3c52294c6a515e11426347803f055610a49c587750a6e210c71d44e188aa350226ec5ab0265135e60e927f02da2c6225dc01b23c9128e3a6930904290e9e1d385770d69126624c8391071e3aca24cd011072a39f223ac6ef0cea404a210d0850da910262b58ca308510f4e14d9362863f00d472f42cb856a0c0c401428d807e51fa143ce2f19a2219c3aa848509c109569d8804529564f5c40e86ea84a32b9ca0e41a789ba1ea401185051bc9058604b92a881df069c1288161182603bc180847481df1b4c1578251034e05840d884d704aa304c07c939301de09b461a92bd232633d2077c2af0da609440d381610362095460980f927260a1c07794f904264b645968e411fdd0a1e12881a702c20eaa077c161034e09443698c1301dd095615781f10d9e1b4c0d8892102c2069c1288637279a1b249d69333060e0c042948637055e4ccc17793cd0c6e0a4c01192a521c64eb41438cab09320da48d78c850a4e0fe41c5889b04a90a1e1e98401094506c632e8161034e0944157863703e2304c1469333060212ec31b82af0d9e09440d3816118260a3414986d326660eac00e8301254a03bc21883a12b46445420193f304d905860d382510c6e0abc9e686d303e215dc0b08665010a06c49d6829321c64a94ace801500460074854892507fe0f4c21889850ce6434c1d441b1855e18dc1438664834f06c40d3828d84a20a1e33b95a6834f06c432e809b0d921b4c1288637055e4f34367908d275a4ccc14990e3254a56741778015003a404c85881a7050e03bc8388e41148250d47a78a12850f0a1c5209435281e284a143c9251c81069e0d8865d0d921b4c31b82af0526005485893330d9e007412890e3275a567480982ef211a4f340d38a65050e4b94284892511a10a1e36486d30362094415790e30c6e4eb4ace93330cba0a4c00a90b1211a069c53286cf003a404c17780ef11a22b220d8c2af03624ccc135c301150506c61288637055e4f34369826b036210c416582c90a1e15dc2228155050e085407c80ef2b86102425384450a820a3418f8a4117622dec09c8a12863f3904177939323520c942df428d9dde401ca0782a5031a2c7c7b58a40850f222c10a41b18da60a1c0b080ef01f209ac1288637055e4f34287853f0a8211140aa81b1052a008c1e9840122520c4411884210a5a12d472041b185de0c04146826d0c023374253814f1c8206c4a1a940f17350a362fb84a729f252947208bb6850f0a1c367826504d6094497292cf055e1b4c12e810f1fde3904177945e850f0a1c135825104ca18dc15786650aee530452d428784d61b3c37b8637055e4f3436487f3196240a4a53426b84a20abc36786d30d9218dc0f8868121b24a5c218813121f61fcc490844723a61044135826904ba180a135c6810862094494b82af21b243ec31b8131088e474c20886c90d9e2bcc00d94790da619942bb80ef08050946367853123b6094426786370a621b3c8ed82510ac607c414686c9098e1a04218895912de058c13482af04d64cc44c786dd026215a422342518a620a3431b82af279a0214128892504c30b1c10a42518a62021436791db04d20a3431b82af279a07c414393af052a5734652801500460074128831f04c21b3c36984c912421a04a00843084c3098418842518d9e1b4c364874d1302094461d83ff21510a1e2988085051a0abc31b82870c96512c8b89247063d192e1578531060e0bbc04287af0d9e476c134828d0c6e4f3436986c903e2055432586850e9a21ec4c0826b049e1b748bb80d707fe0e2c7e48bf68c9718dc157853106020214369831f0732100c31cc86f076115a606b91d28ac7197426745318a6211d615786d301f20c4431b829500460584077886f080611d47e48a608a630c04369816101de21bc201828d055e1b3c364863703e20ec432e84bb0e990a36369828d055e4ccc18086cf23b618dc149801d21c64eb436481f115061974335869b12de24b44568dfe8a532494077425584aa2df2146c2af01de4ccc18082ef0d920a343358528851b18dc15780ef05264ccc18082ef0ac614c414645638c6e0abc077933306020bbc0f8826d12b214c632e85299f922462288c4891bf1143e31b82af0cc9058607782af0c6e07c42bb8161052a0a44ae6801500461994854825107fd142e09990568a07295452482df148905862bb8637055e07c40b0894f0aee54ac33241618c6e0abc0b08125002a0bbc2bb80ef0d9e1b2407c81f10a06199449f90a900de3f24a1a83d71eb9140e31b83010aee07c4a1d41618c6e0abc14985770d9e07c4281894f02c1140e31b83010aee07c4a1d8637055e0a4c2bb86cf0d9207c43a6892118c903be15786cf0d9203e431b8503060248f4149850b186a09b499d850f0aee03bca3a450f81f248f49d080d303e2143c4c683f88a1f0abc07c8503247a0c0431b82930a1630d410a450b8c6e0abc07c8503247a4e840698301279a1b3c36481f100ce389c218894f0bee15dc1fc8099131a1af40aa850b074a512c1d5450b95e6454452d45038c6e0abc07c923d0529094636786c90e9a260489640f98c6e07c404d830d061e1b3c18395cd052a0a44011801d02b603e42818dd704a210c41648e2728f6142a286d04f1ec6520c7fd4503860e03e431b830f052a008cae686cf013607c4281850b9242)) (q (ReplayFast.packedGroup 6 0x50644ff80af165119be12d850126ea0c3410981ed0e2a0c2c18086cb13620c9436e930900222c2433786710bba156c2ff88e88ce317941ac95370d06121448f466f93621b2c43d8a210ce23f02280c2130e2a0834107866f0a8221cc4b08213041e083433785410bba1c54882837f0a02084c39089148a030c3406987210da60c0432891130a02133494f466fa6ee1b2c0f68e1d060221f418687150d5631941648ce90aea058c06983a50ca30c348a88b0728322f6231fd075259918f605880b3148118363118bbe8c17185c5e842d785ae2b22301c08527f60da4a4c45ffa8e20e922c6c5110749158e5268c271481156633b8dd128ad140669d82b5152513960cc819f03a10d7e55a8add139a4fb456942f381624c0a14bcf731d7208d47954261a72210a20a5d47119e2106205fc0bf126e375a097c12f2855033e067804d0346068428081c9268e55ec854854302960c0c15a8de5052e098415a40d59ebe412c74e905b0052417a067c04d05e6033c72a80d485e7043c06a417b8d560bcc3d440d581aa013485484e481ab034c0879215053203541de80fb278d052e02684e502f606740a58811024204241b6417b89ca03549a385412242150c9a89217009a066c0d0850103922c9c97e91211ab205ec6c2835f244a21da272c0d5077a13940a780d301f635646c28c25277513969a385430882111c2438cfd025e24920bdd3b70f0e38aa06ac0d5077a4d1c2a1817b08924bfa0bdc17b0212044405f8b2725a642dc27240d5809a532c06980d528d646ec0848111012a13a479f863d164d0d7e81a889b06bd14161c68f608a0336dc0d0892e877b0e648f78501077a413c1cc81408a030e64241918e877b4bec1cc921702820d3c29f835100220df424192bb1df214046ac83bd209503ae9ea80eb124a0dec06880d301e2375a1decf5b077a4142280d04b07de3be21dec23b077913de7538e59051a3ada277c5ff0e56291c47787c71919136e75688d709ed12b61538e5689274f3c825844f20bd11260268a268207036c081918b2485108e75f8f3d07da3d8a207c6c70d9a1aaa1b7c25b26110a56a3883f102ff18640bf415b85de359404b8d5d0aa2141414a93cd0b7e00540ad892502dd0b5e2b18a4a85ab012c3569384834b097ca38417783b629720bad18914c5058e7c3837f0b1a27e207cc0e9013603e4134800f226e00f471340f9861e0c34074809b28ae489483481630d4a128438794e901f20c1c3c58af5152a2ae20b1d225061a009c47880e9013644dc33886a509421c3ca7494572132108c8b9830f20d22a84a04878b102e1fd46c282d71519009e074809b226e19c44ad870f29d203e4013909925fe05ec1b084930c162e5a013c0e90e1e026ca2b825d061e0c1c0b1808517d61a94250941512b653a407c830d244a009c99a84a2804f41a4013878b15e9009e550906902ea460455a840f0b9a009a0bac17510ae2a7c57641758bde17b44c58a7a82c74894074809b0e1e2d74074809b0d4903e607c85e30bba03a404d90f701f217842e380e901360c3491281ed03e204143d09387061e41a455086a5094241e207cc0e901360d82074c30d0c0605d407480cb01860324007893702c603e437386f7230a03bc167861b186903e618680cb018603240b18983211630d407c8dc882c7003c2f08ce9186a260a074c60302ea06941ed922501d21a0433f867b02c633a42ee85e3137a07c40078d7b01f6552426691a282c705d418780e9230a1bdc3738559080503a63018175061e058c07481b90a0103a60bb802300260c348be9449060e0c3c16993c301de0a5431f945104da078407487451949058e186860322fa51240ba81a5061e3fbc256836f04ba0b541098d2b02c60b4c778892706ce1bb20b1c30d0c060c3c1b782d50426083c0f09449244a0704aa48163250224dc52d84cf1962013ca6042d585aa260c940804704290dbe3018175034a0c341878fef095a0c1c912826d186a4af49e1836f13060b449408449009e03bc91a84c9092d12b638890430bc248947208e5b0bc20b4c0778dc8834b0c3c18392250c06128465e8b2c82eb0c34912817511e20c1c1878b01076252c47f780b3034a097c45a92330e9e1ec495a8ac3016623c4919874b2266036c0da84db0db2473462541a5861a0c3c912817507622c04183860304da30d495e836f09de06921b7d09925fe43ec88882d1059e1bdc97341a5a44a0c340ba830f16021e2c301826d257a132457a905282eb0c3418783b102ea49bc369830d04ba48d49128b0109f23fbc301830701de08b47c3815f034a2cb426481ed0c963ab20bac30f061a097445a9235244a2c041d884f91fde180c1838269061a48940ba91850d02171c04f8b2d09923ef48c0821914ce31220bac30704ba0784912944922fa192c280822b02ea06641b78015009e12b40b18b2d09923ab2256c26905a60b5464f90fb052a32142a8900482eb51240ba41a58c060c340af8f8704ba22d47f792251602078416882cf25421b9c0e084ad09920692256c30d244a3ea43d0860d2be623320d2d225034a12b495f8f4109df51a4277922082bf08340af464b9b6e056c7d44603861a0c3c54145ff950237bc53a421d82d6086410e45fb8b06337a2b4c5fb0bfe08fc0828b5680a3053c028456382722a1a298cfc7046a) (q (ReplayFast.packedGroup 6 0x2b1425a8ab515aa036456d82bb06b5036656a80d902b24894526835f09ea2b6490f85c7014a38cc90a815915ba0b745628a61096a2ad452691d10f62212438589cd01a602bca2791ed0c1e179c038838d0726167410a8edf15be510433d435f94c212d455a815915ba489452691d10f6648544e680af22490b7616e871323b6298425a8ab502b22b7416e9225149a47443d98d2901b21c2c4e680d315aa02bc3b189a1224a3c0c0d7846f031d0b7656d84a515be056456e84b5156a03e452691d10f66206c1998ad481b312d455a83b10cbe2b5406c8adb23e60d6a06cd2150762197c9128a4d15be056456e84b5156a1c2c53082dd1532198c32d89cd0a0a268490d835f01b20f7c3c092c50dd70c1488843b1896a2ad40ac8add15121d549128a4d23a21ecc3b18d2911722b549578ad901de0c448e98d072b2e170c37583b08eab12d455a8adb256a1ecc40d8755094a2b1415d89068eab0ec425ac15915ba09944e6830d149a298412d8a7924320c0455444a581f22934252932f15b62b5427d826524422ad2252c4b5298e129225aca4d0cbe33ac0a78ad5139a293453080d3015e3b0c27d94c715b512962528aa915b60c0455a878b0953128435244a581f2293456d8ad509f60b9c0ac8add14c2471c4e68a4d26722b5456d88b90616261c55a83af233108a614e8f6482b3099c114815912361a7a1adc0f923322932114c22902b22b6c1ad84a1211212a21adc1590d3d08a60ac8adb156a12d43c5415982b209a44e6825f14c2489490d4159a98e08a456b8ac50f722b4c1ad867715322b54252815904be29e21adcfe304522b5c56287b915a60d6c13489cd06de097c3d491f506e21f9c5308769229a1d523dcc7a929ed1d563a980ff015e1d523b4c717097e53dc3b447a9917200f23d0c23504791d569128a4c8d3f2b6c3c58ab486530ca434f44b780b24bd21b7c36f0f5202943aa86a50942033c1cf84c3042a515c182830b096e49123aac65f06df1ea41b7839f009228c21b7c7a906de12843aa8aab0f4221f41338f2304ca096c07788cb17b51e863d4836f09421d54555826504b6099c10a87a100221f148548d8517b51e8638d858f28da38621b7c7550e361a948b395ad2b523c8c31887a1052600741b747558f721d543d484c309423c8c56d80ef11961e2c60647558f721eec79187551eba0a9454447bb9fe203823aac755227243641d747b98f72013c95f936f02423e9c3aa47b99b0a2a223d4d54d12b6029442f47a191962a221b7c36f04291a0e36e82148a0b293405789cc89b715d436586190c2e097c638926a814b029430c86170aea097c1ab8011009208546d78d8e86a714147a540a58aea0d3c3d495310f42003c2ba947106b2171c1a98b8915ba27345308ad315b602942f680dd0e120c34a6d8a4c86a715d41a9808306ad0d4e63987a10f5238cc2ba94450da626c4352953126f60d64341800f133251c41d480f929f61ee4136830b14c208541a982c92522136a3dcd13b25891ea63d087a90aea38cca2289b10cea003c4cc90ad28ae51c41ac93a706ae31d400a8d851ab23f9461147a9a8e215d43d0800f077a0d647098e97042a0d4c61a810c8f4315d4a389445118a09942e39215014b2b745698ab510522b6a012c0250046004c4b5808501491e2604b94748f0f15bc2b590648eff01d421842df95822a4416f8b028eab346c55a47459e2608d47e2473383d6074237dd1eb029d1bd62a5837c8ddb15c437d46eb8e1e1b24370c65d261903a6074830b029d19ce4ee8f7d1e8e11a480a44e7808600ec77044dfa5a6463448644b9807638fa24ac04300763b92246c70f04721aaa23ac98128290cde04d814e866b19ccad341e1829e0784408421d807e52820e0d1330f4a0872075c3f502fe20ac8aa80eb074a45541fa85b70bca03ac73c83591dae1b4c6d18cf7082610441b489b103824df406983071bae0c34246947a83831b2c368809f022248542648f49165630bc0aa92d3212a4ce2075c3f50da238cc4158ed70da6368c8aa85c70db607045859531191e0cd42408411136212540758dd70022034c1be847504ca1a0462143359922029c96184b917de179c19a88052aa6288a0e0c3f50d960d647198da319ee0cdc25c841509be07040dc8b2709cd137e6d184150da233dc1fa80991bae034c088921509be550426344b98972551418680d2866f368c1fa848127b210446eb89b128d60cda36dc3f50db214fc6d18381201a454424093d90822375ca3581e9091226c236cc5b702fe179235ec37b09820dfa35ac01b0022207408793d70dd50f0e076917d0102084cabc8983078649e234fcbc704d227ca33dc70f205211d488494e88ce31c1c3818ba88cdf10648b6812520e90c7618e84288cb31e5c85282b9218a002c102431b8062157c18d40218eea00843b845558ade0a9c349930b1afd1406153869128090f562aa85470bc90d4e132825b06a6162c9bb435384b6084c280937506a614fc2a085730bc615d4108801b07aa4a2c18680d322a2287c58390e928323c0c77589bb1dc11946318865886a719bc12d850126ea0c3410981ed0e2a1b4c18583010d960c9436e8c972612070c0088b0927421944510896706a625c477a8a1e8ca319c41a986508ce30c340ff81ed0e2a17742ad88e9075a51c48a88bd916e2) (ReplayFast.packedGroup 6 0x4ec4195435f830e0d7c1878b8486bf46049a78b7886570f6c2e040f381e60be615f801904d903ce8a8821301e608fc15f80a100321f7c8a88381049607c45e284e703be07ec3b78777214a1f04195901f1fce3e2499090bb0402014c15b82b9254641bc17c93b11b8a43d46f490a104764394335872a8657080c7ca83851f05077e05089c481e70e0407987df03be4af42654223814211f20efc2bf01421212079c3810032454483880f327a2088c33b856925d103ce00792a3008e018402e80f3069a1f8ca0a81df24e5088e0f88685070200648a89071047e00fc10982230e321a1411f80a113462f1419581fb0ede1e0c8528203203e3bac9908235043e080417382b90ad2200c8374223a2a2084c0f882bf014200643ef84a111e2268c5e2832b03f61dbc3b88783214a1ca4101901f1dd64c8411a88610116167c53582230bd2522215fc2bf03e30a6400c915107020a940f842bf870200648a89071057e1c6c342832101420c2c1098bc509ce07ec3ba87a305c20adc19582b920de524ca0a88d486573e547c186a91f110afe3ef838126b507c69af93d081430e048a8825500331f7c8a88381021e042c08981f106ce00641fe80a103de028c2638d391265028607d9151021e157400cc1f122a2043c43791510032043c07d80a10bb20f52050d151021e0d9c0f880a11bd20d7c34280fb0fbe12841ea832b1d4a128c11d82be894709947bc432b8fbe0a9c872869b0d3a410a050c1f122a20d9c6f4810f06be1a1407d80890046028489483d506560a9c14d90e50a3e41ba195d1290a323a9415fc4a31dc102861c09151021e09a400c836709ce07c4589821304ba02246f480fb0fbe12841d680a10bb2222c7e489a307aa29b40fc85ad223a567c4df85970c0e18243b787830446089418b84c725b2121c535832b280e208440986af0fba10dc15f8b6e86cf0994722836683e3454408780fb013e07c42aec3db07ab2f144d18c4d138907c68a880190fbe09941b38685021e097404f826901f638cc75483d5215a07c48728af90b6e3bd42fc41f18fbe09941b38269070207c42f2870f242a15cca6a41f1a2a209941b38685013e043c07d83db0aba07c43698af9095a162a2aec3db22a2043c12e826900324ddc13283670d0a027c07d893d0aba15cc87285f9854e162e4d18c4d1dc23bfc251c6a91dd50066aa286e90032476c1af86d3282900668a8810f080645440878a9b1f920994aa285f90bfa084c3ef83810946505443789010031128e6ec872a86cf454408787df07020d9c04f82131bb21216395847d9346329c11a8d4886cf454408787df0702132c1b38403021b55e40864367a2a2043c437435f8702133c3ef42fba2564f02178c22b18a64dd211cd29f2ac23e62076c5830b023e2a012c355003b007404285e30bba00945f5823921ee11f4207858b042900960768265004903b600e808504d234ac782825d17d60d9c10a4025803a17742f19215010a027c2e393d301da304c1d48beb07e20fdc1a49549004a0bc459682fb236a1f5c8bb42fb890a2a0c03a88c485e30d241af918281db4854042826909920bc407683690bfe1852178d21509920bc425093d30b8e1212178c6cb0da200742ee85e304d21a047c392d9289237344d888e506220bc417d448584d2089c64695db11dd0076369826907aa0d64042801d1cf20ea42f293fb075616dc12e935106ae3ad400a8215236e111c59d401d84d20f5490a8359010a1214387941529d2256c00e85b7281631d401387ed0e1e02148c684a2803b09a41ea848512b65054719808508fa15d41d2870f010a180c00e84a384ba128a301c7690d791216350826906b248542648603010a009c0a7825d1d5212147318dc10fdb0e2c06a4485a42a132424289b08d430974132921509920c3c6e686810835125e24b92228ac7006c6b78cdc89df1c3c36587f329d2431a1bcd1371a721a921bbc37706f2152ca85449584ca2a0a20dc26909de043220cc125257d0dae1b590b88577158c15d835a851732547fd414b864a09b207ac3db01a63bd2078c9090836070c8db80f1039206ec96180e904da0c3418580f507f64aa41d240f58702034c45f838b149a1254675814f1eca3ddc2808f5081d3003c2ba9471083a106c20c814b1c2603c437b86e90692003c07a802d2596242414586a1165a09b4074830b138e29cc9f38d8514b226b454747eb8e8a0a5c2368ed0848755348f7921e82d316140b482428fb7033c1d247d9813637223ebc0851d6a552403681ed01da0dac2a8828b1af6008c8ec828926d63312249c49324b91f4e01188de83cb07940c547cfa17e0f8ca7747458e8a08dc11d8ed88f9745f44af47c98e423a42370c70f0dc11f1e441814e8f7f0cdc9374659853a1962328c6cd0ca10a3622a828c8cf315ac4fb443d8ac24e0a129c24704a50f1e00983c686bf19e421e412b82560d7a013c269004d12ee00884ba863f010c18f41c58aee50ba00fc1b70389007600e801e837b130c0de465583e219523dec32d1c491eee3778cd28f730e04a5247a98bc641aa3b4c06318b91d567368b2a8a0b33945bb42c991aa0b240bd44b5a15e4632252c56505c90ec66a188f886bf124462094ce86b730a450342bb8576158a16ec63d13f602d44f342bb8c7a02d44f54159a81a44c445b40d985ba)))) (q (q (ReplayFast.packedGroup 6 0x37e7fc802f1f46461c2dc809f03de037c19c92b90f1a565c35584e700361e044c295a30ae63f9c07985011ff9037e0178fa30b7207bc06f86e11ff9037e0178fa3048e3e0c11f8685013e3fe415380df29a635bc273890b17161dbc1c090a527620f5206fc02f1f46091c1538f830d0a3fe40178fa3178a159c047c2ef1f9500be06f815d28ae00bc0fe8f3d01be1a145e2815d1ffa0a9c18e8ff3007e438c3068fca805f00bc7fc81fd1e7a23e43ba87a302ba3ff415380df0d0a0adc171402f81be1a145e2815d1ffa0a9c0fe8f3d063a3fcc15a8641026200bca749170805f05740fe82b501be1a145e28ffd054e3cf418e8ff326960c0c30987170e324f4c0808213005e3fe40fe8f3d11f21dc439487770e6a037c3428bc502ba3ff4153831d1fe61dbc01f86a5094239cc44882e51fce1e2c57f808f11924bc442741019ff207f479e88f90ee21ca40ae8101042907f606f802f1ff6057411086d103f908867f980df02ba08843428ffd044b18845df422187d6139a0fed41529d215120aec02f0da63fea09ed4e1083a521206fc02f1ff61b4c7fc8bc51ffa347c1538a9301be3e0c10a8101105a20d432c87791f96336c26841019ffa00bc7fd8d1f1f0604047f98ff90b062f1444a859f070203cc30280630da21b2c185830515e6404ca3d848f1b9904ee32c82b90f3e0b8a080cff9054e2f1418e8f3d055a16ba06fcd1f1ffa084c06f8e72811f3fe45e285370a66023a06fcff9054e4d0c3b88729087a3f9c3ba8843006a2f145df8e870a6e14cc7f9808f8b463fd41c08736805f04f411b856b005e3b842738d0e805f0fac09e85ad046e15ac79e803f02ba39cc15281fd0ede1ddc3ba87730f061d6439a87a31076349411282210012003406f808f1b1601cc09d81d5005e04043a58751226621342e8944725ae0af4171415d9e7a00fc09e85ad046e15ac15281fd0ede1e0c69282251dc200340449399030e50da09ec2370ad60b9c0ae86150b9204f47f9934b056e3ff479e884b0eea1e8c1538d1f05c504f67fe8f3d10961dd442182a702791856077815d846e15ac7e585c91e7a00fc14f81fd0eee1d64a51815d0c2a13fc7fb4615846e15aca2642eb8ee620ec17545c98b920fac77045c9987a1dcc41d80a70b8e21bc175444d8d121a34348844c827b347c09e45af9f96159e31186591b7d13461568f3c885f08ec7504407a13a42c21fbc2a505363ce21dbc0b9006215bc0fd87710e5210f42ba83b72a8652346ac8f4b0022005424186f522e10ede34883810a260c5629b8bbe81730a1c018856f03f61dd442180b90d22193a05cc0170ade02e47b0811d87b60fc42ba804f2a860074007937f030e229c5dc8487046a3edc8c384e481730a1c018856f03f61dd4421876f0fd242fc046801707b615d41fb954307020e64704905b209a407c26983150b9213843108059076e10bc08e85af0d1a02e420343f79eb60a1c0188d60850f15d4987828686ef0e641bb42879d460ed41438e4f08de3a72143c017076a361414383f107ee13447278e9d0ace3a62268ce931c9a0a3474743f7802e0fdc1da828707b63a7472790871b0a15bc0fd8777101a06347148e691d02134428345db915e08521dac2870aea550c1cc83811d4600ec2b782a703f61dd442183b51d121a449c583e58a6e19321dac03b0a023a7a143c01707ee38fa06ac4d10769005e00b8e97019e029474e8e3f07ca0a1c7464017802e035474b93a7019e176a22ed063209a11747b045db8aea0d5c00980a5042a364430a82878aea1b6209fc4c71ec1035609f80171d2e4e9c06a4017850e15d41ab8017002a1c442ed8617205a334435c8b94850f15d41ab8017002a0a1a09fce97274e0ef40678575042a2fac09f83570022005434082879c6633c436882868d0315d430c825f0c2e36bc81686b9261104fe2b286811b0a35fc34887770eea1dc43ac88430e52138421e8f4d1dda11bc09f46819eca15946c2811b204a0e361c68c368c2b18547888f771f8641b483f823522bd185630a83e51e0e3b141468f188c2b411c7ac828d207d184e15a82fd2695181e10a825d26e9180ea5f90188bff406c7ea904920b23e4414e93628bfb1a9494f84ad15251576387855c8bf34c240168049042917a611f909087cf3bac81083e7202d17662578aee8b83260436b457f8bda15fa2c5d08f1d4115fe3818612836306c49c3455d8cd21a8ca5d848d2309147e1b483bf250d1466378841119fe2bca1fac3f501a5131e831904d051a416a251d3a1295512165918b1f09da2c8223ec36901e10dde241837687ab3fe47c18d4b1ce50e1675f8f61256e3ca21b3c0af24c90d7e2c188b28657018c80942f98d8e1b8215fc7db0751088e7a58f6128b2393a0f8c98d28b50726345857f2715050e76d95931fb50436109915081e703cc96182f929ce1f7c00c9151070203cc96182f90bee107caea81c920e21cbc26384cf0286256a079c0f304be03cc15f80a100321f7c8a8838103e2565c9d8878d22c625a41fe952b0c36043447141f181e60cac15f801922a2088c41280a109ce268c0f88605001e01c41af83d51d5e43846f4874b0c2e1f744478bbd16e657ec5e0803d02190d7e00c81df0c7a270a195c0f32462061c1c091510fbe00640f882bf0142128411181df1346022c479835f223a) (ReplayFast.packedGroup 6 0x1dbc3cb94f3056e4dd411f94c31be63ecc4308efa81bf00bc000800720aa415c2af8e9b0702416494f8035054e35fc9c5877510860f92030c06100da0ea2003c0070d0a128402780df2536001e003810107024d742544101800e0e049ae84a1009e06b409584a680430ab49b74007800e084c0108101094254c459641018942013c09d9543235a0ea4080806f02450406aa184a103da04041d48591235a013c955843915fa4dd4093824d0df9049e0d183ff09424aac9c283c9024d04ee0f681010942013c09d83a90fa606b4955814c8277150408084a1009e049c095d2ab09361b9c29341278942048c0d1812702a20c0ca1888651f91049e09281470bf9048e63b814d1f0e244409081230c0e50f412d87328203128402780df8aee0acc33285a72a6222145964021894207b4254935d0752459c15985a71e46013c0a787bf257e137c21381a307fe1bf420983d8800f128402780070da64dbc2fe4007855a0acc14c85c70426001c0108fd920b63a7c31184610aa900862b082ad0532084c01085a30a2620c47348e9d1086188c2308d708043084c14c93510042216c3bc93430972242a010c53711b9001e7519063006a144c9a1856505ca15f43bb87710e6a1ca403c944f0a5d000601781010942074c0008f951f32158434780070d4a0a9c5498215055a3dfc31180df1f2e3e4c23080210b4a07ec990803b0736377c76540df83a600047cc84a10d4a3e5434782a715260ab47bf8623042a001c06f84611f25037e1538f951322169411d932102ba3b2a003c0011f2a0e5472e83891f12018c1c081d31f321a3c250804f0d4a0a9c54982ad000e049caa184070256151c0c0888b28ed001e15383951cba0e043478f8f089e037c01d815b1d9500060e984a103ca00042b2813b05320ab4352929f042a001c7ee82b903fa08e41c083892046518455141fd9fba0ae430e8557024e45c496c8aa2800f128494f82ad0532159402780070c3a18843118fdb1fa6049c8b881fd07020e241aa8fcf0a7e151c9d28491091e265c272849a83fb0a642c18da5171608dc11d877b1f3e3b6c11f810f19cd001e250929f11ba160c429885b10aa42943bc8729187207dc2cf8007007642f4410823f043616a42e58fb91c563c0209dc1e502761a3c0e984a10d4a36e209dc1d309424a7c82f81d30002169c9e784a11be64fd43528bd4800307940e984a10d4a4a7c10a82950002169c549849309c60a9c82f903b08564142000c299055a000482f813b1fad000615682990aea160c0fe8fdd044242946b9838127164d440004221905a0cfc44a41fd853215d40fe8565057208843b781fb00764d447814221a14a161c9b6902283fb160c2308623067e16920f2c1d30942418c2b7929f03ca416c15382ad08c23f6498382b910a6216c3cb877921964e220f2d0630d4a4a7c6dc41d38566169c9ae8381009e055c0f2821525ee07f42b286970e4620b439290a51be600045c5829b03a50006000803b240e08120fec221203d074e7e981d31f9d079602781571efe3e54159869705362a4c0b0c2b3066d0406017810102c2079498e8f9883cb07f41f5935d25760f6c6b990651e0630f43b790a50f2e08947dd81e505ce0bbc2568fdd057209e40058276844b0bac61e4221a09a0f4c7ec41fd90ea058602790551f2241649ae82b30b4e055c8248fd505360ae49b194f320361e641cd90ab10a23a6a080c02f0202047e1568418820300bc027810103464dfc3228df30532047c2ff821502bb0e6c0adc10f2559047e067935107e6047c0ad8f951fb2413481b82b908aa1e6a0adc15b1efe3f4c7ed92e31fa1056e2b0869102ba3e3c7c6845505b2138208fcf9320b63f5c2b7904b20ba40d42c186230662228c2d5879c820300bc08085a7023e3f6476d8fd30d2200ec112411f8c8a17f42d3829d023e1a44549938702c23b2c01d815a823f3e5477f904d0572047a0b0c29d0d222a4c15c86590f3e0b843e3904482030404017415d8d2204ea080c2990202000401d8ecb1db63bfc15c90cb0efa0812080c56f053207ec3b8872902023f647bf8edb112a0e0495d8d7307b616c47ed4101853215bc0fd876f02020a640adc56f03f61dbc3cb90a502b63e5415c88a30b0e413418c901e82b7188c35b4101a0aa19647c840df8ade335c0fd402f811e3fec06f8ee109ce08ec0ad802f1f46444417781011f95056e7f6912909b904060478ffb01be3b8461e876f214a3fe40178fa32b2e229411f8f830b06372a06fc02f1f46037c14c815b05363f2a06fc02f1f4604047fc8e7326861dbc85280df0b86023c1fc825101b1037e0178fa31c561f9406f4101805e3e8c0878cd51e7a05840c38097275601140478bc503de1ad440e802d1fee0fe408b959706ba092422b86f91fe5037e11f83d4811f023c3698d1e811f0574047802f1f46027c5e280df19b607ec79e8cd509cd037e0178fa302ba0bbc7e580df011e2a4c17e8ff9178a1dbc3b8872903fa1814080857b0b3d07f60178fa3013e3fe4369826d1ffa091c32c8f82811f00bc7d1829b011d05767fc802f1f4616e404f94d3245e35bc43284e729863e0c0ae82a70da63ff20aecb8b07024ec2080c5b90c0a573c12f852f003645641c0837b01e5037e0178fa30202037c363895a82031bdc8b1861722d650546e880a307f5)) (q (ReplayFast.packedGroup 6 0x49dc2ed4231a646159477f41d380ba29dc52f815f15a203e41828ab3277e244c5538a4b0d2e48643c589cb242a2b320afc17f159d01766d4820704ba017410a82ed1ee9017611f81b5159a36a410381d304ba09ec10a93e3009245f40af805d0dee09f49628de3046109ee6d4820727364af46d4827f1592132c8b88553055e4a4a0e9cda9040e097488641b594ee36a495e851b259e1e2c559417f84d206d44e58a5f015e05fc9188a4a82ff2acc0bf8acd259e1e2a0dacab314b600f41348da9139606d412f94f714ee2b1c713938d01b617c452f874b0ea244cc1628585260207fc38382d104fa313a0dac269139605fc3828acd259e06d412f8a7682ff00f416082691566272c6d492bd14ee4b640ff803d158e46247078793075a1d449c680a707fe2b140598a5e816316042c18f80808302c4281403d8bc200f4020817f2ba90106369827b007a177c2f095390082074c13485e126d1074e13d86a5253e074c01e826905b20e842738bbb144a178464580b305790b6616c85e101490b6601e827b0aea0f6ca1442bd9dd63bfc2808f0284f703e41348cc10082186430b85e128ca09ec77a80d883a7010401e81d328ca03ca0e9c03d0fbe15d41c083550083010401e838103a6454214ac29505390aa66018e8307123a7a14ecdf100020d4c7274295854a06342378757085101062f08041007a185c30c82950752074a14ac0170c62085484286c70db909ee4b391e31a9a05540118e2e84f30a646c284ad024a0b22020c03d074a01041338da90c2e36bc10a427785323eac46542399dd638fc77f8741085907d69ca81f52ae600ec7734225873a1aac244832a81fb319c07e852e807b09dc2fb803d042a36bc112403d84ee17dc2ef823904d2003c031839d1a2200f46ea867d099509de11c85e1077a1c44134800f04ee0854031839d007a548457991b321ba1b1c2418881244509de11c85df15c23754154423984d2003c11c827707361c4401e86d30d961fcc21086170c161dac24b42778472018cadb8269001e1eec4d8423984be09dc10a9029047213ca13bc3ab042a1784134800f09b508e6a7085f7091e26c2112c25f26e908862b28ed28437093c80540078732001a0dec57500de1c4c10d9531288a0d642f28e33073e4e9c2da81bd01d2258410a421b80de47ba0f2cd73035b1b4c15a80e9035a01842fe41ad8da60ad40d685750bba079454988a921ed07960f2921501d21b4c15a86850bfa13347c3849483cb03a40e98ddf0da60ad40d68575001e03e40f285dd21ee497c549941907a207f42ce905b20c63f647b0846f031a3b020feca11196629b20f2c0e923dd074e2f091ee81d3074c00e800f0da615d40f2839f002e0e642ee80e903fa2c1464d821483fb00740f286d3002e01bc00785750bba43dc26441e58da60ad42fe41d38da60ad42f080170bf906b60d686d31a7506b619d808d1ae50666acb8fb682f30e4c017413b827639fc72484691ced056e7b88ce52b350546764847117c504ee6728e52825f00bc229846b0e92414498a94ac82573d8c827828d20b9049e89480d8824705741c99160806f00dc1a1412195d2183a08ec48703a204bc2a88178807300e472580311d7900e601980391c79045e15a93eb1ab62b2a05cc70b0ce22eaa030d54d002d013e2af90cd168d001e1cd821500c216448bb841d042100060178001011a001c9ae80b920b2013ca4690b106a2415c82a929f0d4a15041ed82a715260ab47ea8623022e16c477d411797e61f948cd40b987d6550c29f804f2576045c08e8199033e527444f830f08324afc4088121049a120405c8210823b550c29f804f257631dc8c6814f1b06439c108824d04b632a403781ea822f084caa1853f009e0974a4b9485022e46340a78d8321ce084208bc7af1d6a013ca4b81ed033e22f43b0814701733e9c095408d805e000406f811729ea00742ba8123073207b4027808d0b4e053c95f84270cde067c37e824d1aed0236a7a935102460e7c1da8399070207b40278299055a0234a7a9351002e04d42b781271dfe416c81b80b9023a4e8a093c56f006a07ec3b88729024e0edc21e9016824f50643f88eea811b408c8318fdd1e0640ec02c8581006a4d0c046876f1c461c94828932726fe11cc4534117805e000406f812307320e7c09382990276048c09383eb055a0a641cc839f0702013c08b81511f92091cacb815b0a820ffc8d6415d885e38fa0adc72d10ca0c0c6c141518f0e07dc3b781510d2236920a8d0611d3e407c7ec8035065a188c4108ef70b5a40dc4528fb6829b45842c08dc32041045e08b91611f92160412395972042405c74a8eea822f1e1c14c81f70ede1e5c0a88117061e05320a8c5370af60ab414c81510286056c13d41518af614d4156829902a2056e15b815b0332067c184889f0ec21cac12684c1136d056e8c68211049a097412d8ca90e56130c0f5415182a23a84a478fda82a315ac87e85d682773a8c811838d20c5049e1cc81270257169c0a792bf0f8a048437e88c11a0a127c37386ef049a4c22093c36102470acc19b82b30aee07b437f8f2307320e7c027806f25b5037e0008213000200bc003905507023a6c06f80350da6416494f82a702030c549c540df805e0004003905701be0acc0778fd5000e169c82483a91d36415401a829b2216) (q (ReplayFast.packedGroup 6 0x389c0438053042a579c0818381201a03cca7094f7099d040e01d803d0c0a11e44a69060817b15c401e8605276a11e43b890610a2a408204ec0bd1a65021e01e8053013a040c01780010092084c04393dd007a45842b281570b0600f4302859f106a1de40bb819799b63d8a0bbc23b00a5055e01e916107021a4491693f4810f02740818381007a389c01782690092055c8be808682af00f47138103005e046c133872a82371c5c7034103813a0cec079803d020645841c7833b007a097c7e495972252018c13480530476415ca908f63037e11b49f84103807a097c30280530206046c830907d028b16ac2d68199206d046e04e8103071e00f41c0833b01e656dc30d871f0e3a01c412f860508060ca2081c03d067621ba04ec03d0c0a014c08d8145013a0cec2b8956f272a1dc43948da7042626fa04ec02f007a389c04e839f2622099caf3817e813b046c0a28157075a00bc024803d1c4e01c412f8269001e3f8c133817f0736295c4e18fef0e5605dc4ba8103013a446c5314157805e0f6c01e860500a637ac2b2803b1b0e1dc4394852f26e21a5c1f383bd2acd051608d825f007a014c7e491612b2e084c89393dd0002160c0ab411b807a097c3028053028a046c8b0821327ba160c4d4800102af00f4302856504760ec47b1411b807a181408d906120fa16acacb90368237159401d8d870ee61dc441d87291b4e168429a85d30235051601e860500a63f2401d81451f723edc2b28d87273a41f20a2c145239641820a2c565276a1dcc3b8883b0e5243ac6d3811b84263e5a082c23b20ad014e0298e3f006e00f408d833b020a0e0407995b72aad041601b803d1dfe014c71f82131d96181408d833b10de385a029c0370c0a046c2b8833b09ce01c402981451d963bfca0b878e80a704147818071006e00f413d80531df505160a28037007a046c19d8fc9114a3bfc8948dbc828b01c401b803d0c0a046c2b8833b09ce1f0c3bc81f91f923bfca0b878f1d96229411c4105854e041471f811b028a226477f4145820a38fc32280370c0a046c19d84650b323bec10a81451afe3bac3b887370e520e0477f94190a5d04160828efb02360a9c2908efe820b19140ab4037823615c419d84e7006e3c0c15381fb0ee21ca43ba87a3020a3bfca0c852126360b8c77d8eeb056e4a240abceff283208c2085c519044900de08d833b057a00dc1ed8156806f0a7c5368037020a046c2b8833b09ce042c1368eff064239bc079859d071e018c1728efb2a42065a15ec2bd02360cec201410b853e29b401b811b0ae20cec273808514be3bfc1c7859d1df607e40858ee2857b046c19d82a390de036214fc10502360cec369829e806f1b4c082803700a6046c19d829f9f92565c11cd12907fa03620f0d597224d014e08d833b282e38fc77f94591dd61cc414f81e11d7d00de77d8eff0d2e046c71f8efb07220cec1d58239006e014c56891a52b4d00de08d83910ae20cec27380770e861f0c16280368473046c71f85710676139c7758eff19f608e2082c1051df6046c15182bd058b117c77e42bd82363bec71f83912b623afca4084771bba0a6c7658f031db6081c84642a3820a3bec08d8eff1b023afc02382a304263b2a151c11b1b023afc34b838f0676139c5c5829b00423b6a13dc11b07220cec0d9c86f1cdd065e1528ebe828b0e1c25b410583661a1411f811b0ae20cec27381051dd63bfc98d90c1105a38fc852821304063b2a082c1b3047e09740a28e3f020a046c2b8833b1dfe505c10a94c300da16441278ed50d7a107413d8f011f9216b40cb939f13561dba13dc591023616dc49e85731e0637742358efc836706cc11f825d028a096c08d833b1dfe505c10a8207053e3afc849811b0676505c77f8e3f09ce22641518f03283209ec77e42a383c2046a14fce3f02360af43ad4145823615c410980632a423bfc7658ebf054a336c2c181450ede3be4852848304020ae414f41b3847e046c19d825b036603cc131c05d14b508e608d833b01e63bfc775857109ce38fc11c94592182355c02c838d0e86098c14c87c307b6173484f8f010c9245bc78141b39dd6046c19d8eff074a084c0418ecb040642943b788f904663afc14c936f036507862c98ef908a63bf20abd4271de9042e08d8eff0ee21ca498d8eeb00c60e743b7879704263b2c16280472546164c0858ef902ae078476d829905450b1608d8ebf057b11b477e423182363c0c2b68043054e242c354876f0eea3bac421839d04621cdc2418ecb0cb20a7e2228eda84f70a9c23583dc84633c0c08d833b1df216646a0411b80023afc08d8efb04623c0c214935508d21dd442186930c9d08c60008ebf02363bec0778edb02320a7c11884631df9046e0008ee11d7e09ec9888eff1c7e159408d8eeb19960ac208dcebf04f63b84083801528963be477f856502363bf213dcee11dfe09ec162829908324d5213dcf03057a12b413d42c59e063bfc15e827b84f6000475f42bd8702000475f84290ede1fa477082ab0ade1dd4421849d1df20af4168848319960b14a328f0085a310a43ba8843055615bc2228edb1a264c1a162c2bd00023afc2148ee105561dd44218ccb2af60f6c77e82610c9e14ec2ce8408857b00045ac8ebe84f700fc15e8f030a123bec7708399007e442c3ba88430ede1fa42b2849d1df2) (ReplayFast.packedGroup 6 0x9407d80c520c23a8488182331ec61dc41598729169614ba062c26914da09740128085074a05140ae823702120314730414584d229b45fc84a1010a0e94477820d03da4a34017825d05be00940508145006e3f243d783ed2b2e4ee489183fd27f21a7a0a2c08504d229b41d2820d03da0e0412e81110212192c0628ba5028a4924159804b05aa0ecc356937f013218fc0b1414581f6440a062c09705e249ec7f44025813e0074050826914da0b7c477815f00ea031401b8145067651c400088c51d9e06b48d982af1d16009414a414584d2007453688ef02be0b7c03a80c5006e027c3d081450032084c040807d0a9e38cc8d9827f19890316019810f021208540758970814314fc062801d013e15d40a2810f042a15d400e85470a7e09a416f88ef02be083405086db0c960df48d988c5284231520a2c26914da00dc477815f00321e84abc9358818b1504134825d018a08b418282de818b09a453685470a863f24088810902ae0b7c47780c515de380c924817f028a4a642bb955922e200bc286845b271d05fe1a38af682af09a4087853f042a057c16f88ef041a05142bb955903d105161348a6d174a483c07fc6911605031606280be819b099404ec1d314b5013e08784a28087076c0904033803a377a006c00d011243b4066402b8e7e298a00fc2ef034d000e00f8003007a458400f8003007a097c713804f1749007e12f803d0006418400f802b028a000c01e90610c0a4d9483e8299054a014c6f98f60805700f40019061245600f4001906104d20fbc1f48eff089200ba00fd05b0007097c0018053006600ac302803d003e3f2401d8b470006014c01983ef003e16b47da402b8006014c01e8565003e3f249da8773107600cc30285d48007000c017802b01fe1814019801f02ae0fa4021809d1f69055e9ca8773107639bc33c823c81ff1c440158071000600bc30293950ee21ca4133803d0aca09a430d91150bce03fc5ba8b9f13ea10946d383812b6e028207fc03d0c36179c001802f0c0a00ac9ca87710e5210b40198773107625fc03880a70aca09a420587e70ea603fc4f493db1c1e19e46d383db07024da2015c01f006608dc7da8269007a00cc00f80030056034c01783f9013214e492482a5282500ae01781a32492226c1f4846d068a1f0c3bc88f88007055c00f8033007a09a419d8449000608dc44d80011f5a3ca40bf803307c616ac2bb803d0aca09a400786050fb2555c1cb85cf02ca0714015417f807a226c0198269089208dc7d683e30b560cec0008f2906e2013408d85770aca181491e95570b9e0594ad7802b906e18740158fb08237003c27491e92741000e08d81570aee09a42248033001e00f4302817f2482000c14c86350d6207120bfc04d2971000e2ea88410ef2361c9a680031d1a3a741e68e9882370cec0ab8269089200f4713817f0236000498894f9007a50c4732417f82ae15dc19d803d1c4e000408d850f119505de698873082af00f46e4409d8b5a2d1a00fc03d1c4e007c027c6e31c55007e019860500a608ec0279597003d021e1549486803f007c30285650066014c11d93b50ee620ec878802f010e3a340ab8517013a405a0abcc5f2065027611d8605077a0f6c2ea4033807a05dc01980011ec500ce01e809d1d4200cc0ef8177005e15940d9817f1f2d0276019803d03be05dc0179311042600045a58d8508fe3e5a019c03d03be05dc01785650c0a00047b1803f00663a84988821320ca17ec7cb4033807a05dc2b28001032e1ddc3a38f63054a077c017807127ee00cc0298157013900ce01e817700023d8c01981de813b0ef41ed803f013a063482e40338aca06640198f9683bf00f482b81770aca18140f08ea103be53c20f0c03d20ae05dc2b2860504263e5c34b85830b3e077e41a87790002065a0bbc03d0c0a007c0bb9057071e56c434b8f630a5e20d43bc8e1f0e7105de0ef801f04d205dc10a8063073a52aa0bbc03d02ee0e4c1098ea082ef077c021803d0c0a05dc8328b4b128d077e01e90210b020cec00f80a703be010c2b282690c0a0ec44a28f6307b646e20bbc03d003e05dc1ce81e107d63d8a0f0c03d1d42007c19d856504d204d41528d8b0a1a5254a258187247906ce01e856503660ac481041b3873205da0ccc07107024fdc1c98737005e413ca45905d051a4192019c03d00e200cc302858302fe0e049fb8393005e522c82e906505560a34110904f0d0a0ddc24194f7098905fe2c186050761055e01e9161007a021c0ae833b0002014c11d8f63054a00c4302856511f20e343bb877120421d6439494f120ae055c05792dd2946413c8078fda82af014c11d803d067600047b182a5010e05741c690210c0a159447c87710e5253c482b83990eee1cd412f8fc92b2e38d49ee8b1b29c20bc41e7887e82070cec000404f80a630f43b887290ee620ec01d804f212e175205ec5770a1d007e19d808704be1814029801f07da41f423c85ab0b5a31ecacb823c803f007c043803d20c23d8c7508393054a0cec4378de0803f040c19d8087007a014c1b8821502ae11e483280bd02ee0eac2c981b3007a413c19d825f1f92565c00f83fd207213ac6da93f0817b00f4029847920c200ec12f8605017a05347e481e1126105de01e826729c254b40bf4157807a0e0407982c129c1040e322833b007a))))) (q (q (q (ReplayFast.packedGroup 6 0x44cc3d68845021e01a46318269006e044c05b811781f63d8c46c8f56816f006c2f780b720c21844a6282a5094902de1348037003603ec152856b04763a1452e800923a202da089c06901f6393c7508e8d054a10fa03cc069042a027c132825d020609a452b8a7502261ebc75a803722c2057417b809f003601e41ca859d0f162a0453e871903ce239c3a68c9680f3159452b80fb00f21cf43b8823b032d044e034821504ba043e02681090222025c715932d0a920bd44ae410180d200cc77840cd806a0402042c0ef119502060408019070219dca2491b308ea0e0400c80810cee021425d85910cf50216034821481030e040348c89201901f638c8f0e80eb098429d840880d302140388069007601d403e86a5050e0064adc913680fb01d40428081291a01d4038803b021e01f40348085003256e41fd8809081d01d6087807d08060214992808500d201d41bc407d80fa0214038803b24fa006203ec26900d20214adc8e0b021e01f40428069019a21ba086c38f005d03361de93490aee1a9203ec069010a56e41b78127204e01a403e80c58942569a03ec265248a01d67228069a42a084c0138069010a099404e80190226043c12e807d0e56227424a841b00ea0c1406287a920ed031696784cd1372465203ec25d021e01f4034808504d203ec8d992d92b824b3c266910f06fa0f0cacb8e33246d01a6066921504ca009c9e9810f010a09a40348b011fde0b7c01b821304ba4b6445a92cf047641e2034c299019a0adc034921504ca009c9e980c5021e0cec04282690036000492f803704264b6496790551f22165c2cd859d03f61dbc3ba90a50f460804170878b280608ec53540cd84ca043c024808515061cac12e948d067600047e49325022d01a690a8e66807700ec042806904ca0974109810f0676000402480cd021a048c54b93672622519408b8fc88247021496c86771c0e1c6499280850a3904360428a5e819b00ec062c085019900ee034833b04d200ec00e8033000200dc7278e9d1de20634525403b80d23a7c01d8ea30206393c1388e9c807701a412e803b009a3a7c7508e9d042a03e48dd8e8d07c6036485383e30b5607fc00d86090abe393c63182a519b607243b787770eea1dc43ac87a30e52031474d869725660b8c74182b726e9031685f8725065e01a408380ef1d0639a42c094a323fe208427d83630c56211c90a8a7c807709a401b8ea101f600ec11d8c3d0eee1d1c6a98e8d2b2e39846ba83ef1d3901a6132810d00d2031452f825d2515043603480c504ba04349458a96821b097403480c5003604142e68ea1003a027c7308027060a3a7490a8aa7159a086427e8b10820b0a6407fcde1005d03161348085021e00dc017825d04ca2a5c14c80ff1bc101a603480c5005e0a6408283db1bc104160178269010a043c01b825d04ca036407fc01b07da297c05a810501fe0c3c9df4105820a0c3c5884105a80603fe1878b2e818b01a401780ff018a007452f40c580d200bc2c580c481ff006c06285cd1d4200741858dcd0cee074a062c2991bc101a6017801b00d203fc00e8ea1018a00bc03480ff003a162c73740ff94be099407f8a5b0586296c33b917d013e398498c82351be60444075864b1c9e21b418882a523a6135a07fc01b1d4203162e6815d1bc237cc1528e4e80d309940428069150e0204050cd85004212b2034c085042606c452d402581f2053a00dc269004a006c7228afe803709a41328ac10036021456785d90f15006e034801b004a12846778269159e176457f4069804a006c250825d075208548b395ad185e4dd200dc0250d0a09a453680fb003601a40468ba501420e0429788330e6a01e2050c26914da006c0348fc9174a023401280a1072600bca458360814309a45674069842a2fac034801b04d229b400e80a1006e03143d08ace818b0074012857500c21b4c2ee90f6814300741348265004a00cc088810901d621b4630897101e618cca0a4069803609a45368265004a33bc8cd9195003a00cc8068c608037097401280fb003604248b580970e4e49ec034866b042a3a6c82a8dfd20360bc48bb406984ba006c0848111042a028403489b281430974012870f0b1d006e1348a6d04ba565c04f8025006e00ec082801b27ea50544628215014202fe03685910d7902868b08565029a337a00dc26914da027c01b810504ba0bdc01d815d0f5e009407d866b042a45842de856512ae0bdc117942500363e9ca3693750cd6406a046cdc71d4100961328025014209a453682df11de0314046815f017e0d5412e8fc92b2e07bc1348037053203ec3d793b9224646cc08640bf821e435c026945517d603043e58d230dee19fc26593e1010d0236062833b04d223bc16f802504ba028445681ed011a03fc0888109009a02fc8dd8123056a09f41408654824707b40848111055e048c166877e824726cc5a640ff810a09a453688ad04ba009416f88ef041a07b414c80a101f600dc7e487af2b2e4ee489180ff055e058c086c23b26f103fe1348a6d004a458407f93f4818b00bc13488ef05be0094536825d014203140af814503da084c107820d021a403409193d903d2192ca70948502220424492879515c64ee4a1091231bca0f2c0c2414584ba4b6410a810f00323f24acb910e818b021410a8085070200bc13482df0532) (ReplayFast.packedGroup 6 0x2cc0a240e981f2034a052d3510da60cec00080a5007a15d48f7835701d200546c2835928e21f84352910103de2cb45cc92bd1fc9072e1628bba8163178c17c82ec807320fc41c87c10e52168c2c080b100720d02027c0cf11123a041f991d2800b001409f83c30395001600284c70aca00146ac8d85009e00fc784910a800b35646c28f651ebe3d847ad856109c2214c42d87e90ef2442c119800524be00bc21a80b709a63d5a1e1cd85027e1594348804fa0a2417c91c8187031a013c0294317862e036c225434da44a034a040cdd7069a25b41bf401980320202006c01900190ede00c8c68876b00641fa41fd803207f208dc0190235003e00785f88767003c4a143b1801e17021cbc0192abd0e3e00c847c83e3003c0f8438980324f8a1c3c00f0ab90be600782f8870b00649af40f1803203c21c1c01907a10df60078d2081eb006407a414b8032052a1bdc00f09190b7600c82dc86f300643c4435b80320d6a15dc01905750dc600c8b5e86df0064a7d4255803209521b6c01921bd0dae00c913486cb00645c34363803230421a9c01918410d1600790da868700644f7433f8032114219cc00f21910cde00c8bb4866300645d9432d801e0daa0e7c019039d0cae00786fe8653006461a431d803234fa18cc01925450c5600c947485ff0064a1f42fd803251da17bc00f1a190bc6007899885db003c87b42eb80325102171c01913250b6600c8d4e85ab00644f842d1801e1ea2166c00f1cd50b1600c8950858700641b642c1803247e215ec00f09d10ae6007902a856f006450742b1803241c20a4c00f02910aa60078b04853f00644be429580322c1a143c01924790a0600c89e284ff00641b2427d8032243a13dc019274109b60078c6484d3003c5ca4267801e33a2132c0190a71097e007899484bb003c49e42458032248a120c019276d05be00c816e8303003c0c0423d801e261211cc00f130108d600c947a84630064a58422f80324e02116c00f12dd089600c93d6844700649d84221801e1bca108c00f12810836007893a840b006486a4201801e24da0fcc00f1269034600c80d081a7006406941ef803209b20f5c01903d507b600c89ce83d300644ea41e78032282a0f0c0191401077e00c8a0283b70064502402d801e00b20e4c019138506ce00c8a168363003c2ad41af803227f20d5c019145d069e00c8a188333006451e4197803228aa0cac01913c105fe00c8a3482fb006450a4175803228ea0afc0191439057600c8a2882af0064504414d803228420a2c019144904b600c8a06824f00644ec41238032274a090c01913ad045e00c89da822700644f2411180322702087c01913cd042600c8a3e820300644e440fb8032286a071c01913bd032600c8a38818f006450640c180322742007c019001d02ee2e680d8810b503c5d08383071e3d4a02dc2b900b60812040c2ff04d901a634b92b28077000c5674037ab2e224a019d4d7099d009e2dd8ab8803b189431484368037108c2389570803301a410a825d00662f1407d8037003200ec680802700662f14034825d042a007400d4019803202049ba401d8222042401783db0182031c00e838100321644a429385025a257200ec0fb10ba00ea00dc069042a099412e8033003609a406c946b0b9a021400e8e33042202042ac809c810b00cc017806901f63a84830839307d6440c7b14037804e01a410a81ff04ca09740198bc5005e09a401b8ce3010a48540198069042a02ec013826504ba00bc00d93d3019229d455f85ef20f23efc22f8ab8819300cc03482150176009c12e801b0192500c52140bb84d200dc01783ed01760362064c01b0e1601a40198ce304d200dc10a825d005e02d40eb91d101b21ecc90a881b0176500c09091fd14fa17ac6b685248177171c78688a507f9021600d80fb14ae297452080730bde48748e783ed017649c43d64079810a3612039d4b7148101b60a78d8480670974081826901f601e4019803700da295c7e481011d9e043c521406d84d200cc01b807900d208540ff82650206006c07d806d00e6171c07181011d9e0324524810f816a06341c240e380362974064c70b0c4e06aca01407384d200dc7e4811714ba03e41348037003601a4520807323a229ac3d68ded226605d2036c269006600dc03c8069042a07fc132825d0206006c07d83ad28e2383c7e48a5d14c6451c6f68a4114d648740398e4f1ec2088ca3e859100da16241c0867b170101ce0c69220806701e412e803300e602de07c91ba806700cc52b80f91486485444d8a7d09f617ca039c11100660134053807900d208540ff8beb0206006c2f780b70f661eb43b19133231209140d581af01c601cc53188c5292203e437486f100da29040ca852b09d229ac2788a6880e701a463180fb249202345d280730e7a1dc447c40b7803617bc019804d00f209940348215020603248998845016d032600d85ef022204240ff806918c603ec8c482450356038c064808d174a22ec0398565239e1cf455b8aa50ee22314a48817d032e4e142e680c101b1032600d91cf14b902de132801b016e297407c91d1148102de132801b016e043c8e7911901b2032490a93d2821f03e452440b780f2099400d91d10066226c90a8abf013f13ec55c407980d208540ff826504ba040c00d8217013e229403c85ef0482)) (q (ReplayFast.packedGroup 6 0x7bc07b860100e6107c2b1901280e700f40f7860101ee1e0411a83f117f101262e3822f191a0dac93082268067005c00f8033007a0c2c182830f068a4f4c0398a6d009231f4641815f18fe31e46248b3909e212ac0c84049806600f402483230f66206c047807f007a2db44958b62811f0c8c3d9881b006600f403f8b6880e7005c00f830b061e0d140398033011e032407a81a7166231b427891c681eb00cc2e385ed166a3efa064c5c719022cdc63780fb0e0617b406e9226811f005c00f830b061e0d1403980330b8e1c2c8e787b30f5a1ec43b187a51092023c96a801f061e0c145aa8c51035632dc0b580af222e063c13781351b61023e2e3882903061e2a039c033007a171c52080730172023c42791cf0bda1ecc5e68897179d023e2e38ba717462e7c5d584ab2bb501fe03f80c9104605d203fc0af1342037465c891d19750126383870d199900ce0198017007a1b4c35c85dd0bc61b44176808f061607bc8eb80f5009245dc3f9837f00fe0852024c3a107520694024807f030246da07ac0170da617742f180a585da1322047c4c9010100ce01980170da617742f1830b05da13140404033802e178c2ee86d305da00f40f78033042a0bfc814832906ca082c20f89b10362007c31d8db1000237c46d44043899e020200fc08f0da61b44365801f0702010c6c284190df600cc09794af0fe646cca3986668087007c1c086d10da600f40528721037a47ac02184ef01e5029600f83810066023c07a85dd00da1b2c36880a50e021a0c0d840a5807a007c1c0808f01ea00cc2ee86f71721007e07c808f003e03d41ed80a506de03fa052c08f003e03d403680fd011e03d42ee806d0da21b4c12f8125007a014c04780f50da2067c0f780a506d5067e180825b066d049619281ea81fb014c1c185dd010200f439092eb098606e41b58329188903d601e8017063a489407e401f811e1b4c6c2800100da1b4409283db0df604bc00f80f91ca203d4737412f864a067c0f54125807a005ca2287210a5609e40dd91ab03dd01b604786d3007a178c00b831d244a014c03682ba81eb0a9c7454043807a171c02140cd81a603f2047c0cd0e42023c07a80811b66132a07ac0cd0e3214ac0f1814f035a06e47d387210da6148c0478a9701e6538486e821480872a4c07a80430b3a0d4c5bd40f594da2c9460c814d18621c1c8ee40438086049c0ef85f502ad010e307884d0ea2010c58b8c0f16f207541b340cd8da6033404780f4819b023ca7084ad03ca03cc04084a1007a171c56781db183e39d460d408f819a020404784bd1fd20cec097408f802e0f6c0668125070212b46f0808f025f00040d64125824a00f4363857301020cac366821b0ca1033636980cc824b15cc040803d06563742066c38101020334256812507b6005c26192251526034c15d9418824b00bc2568de0819b21d4040c6d30bfa033404082930a8615442a59493024a19a412e4125819a0204135828e81eb00cc10a40a1807a0d62040d531002e020435286c72b5a0dea040c0a1024a0202066d531002e033407a85e30bba06c41078c4502521f8207ac0cd2a62005c2a58637059a0c340a78080819b00f4a9881ef002e03e4052c31105121aec2f185dd04ce1b443ff81b0814315cc9584061896a0c62019c03d00c207bc1858385002e00cc369838701033614953406180660ac4111806104aa084c00b86d3070e096c8c98053253e020437b91b101f2072c079838922fa0daa040c03304b61b4400b86cb0da64a7c12a8053070e17742f1826d14de03e41b640618d961b4400b85dd0bc646a46b5878d049635bc12d82d104da0c1c0f5895480a30cc45bd4017814a005c019c6d30065005e36980170106028400b80512a4e014c07c803d002e1b2c052839d00a241ec1ac821305760c2c18281ef03d60b643c28b97090e398a028c0a5002e519406c80f901e9005e369805113621b9c01e8e33014a005c097806103de0b8c5278081019903f615d8052819b00f40f7814b06161d549794081a8ae070c0dd87610429018612d803d05fe0854a618209014a014403089b10dce04bc260945701f207ac3aa803d06b2128447a80d901022bb457780270f161c241828bd3188e4714599408180c20e0404080a5002e04bc34280d915f2338c25085c7095a319c55e938b01fa03342be94b314d6294427f8530825f029400b806100a226c437786e7007a0d64097830d03de0bfca6192c50b1904be097808100a504be10a803d00c2029400b805113621b9c1ac812f03de0c2c15d805104f104be10a86ef0dce081c2c6405180c200f467886f70b66085464d8fff06ca0c04432830b064a093c097808106b20e9494584170b7e0144798412f807a0c341b28214810303ac030803d01a60c340f78215049a388405280cf04fe0afc20e808080c303a402980a500c2023c09780f9052a0cf419f412f807a0d6402980a500c2023c369812f01f20a52097cec920020a9c09780e482bb496465a40a5807a38cc07486d3014a15041d98053253e03e4059c2dd149a2f24057815c814b1b4c35280e9014a00f42f285b70da6014c0598ef51c660bc46cc83ab253e0e84031808317920af476780f9169d02ce01e85e50b6e51147198359253e02cc07987b9201a4f8420e821325b207bc180830b052217f2059cc8b1776) (q (ReplayFast.packedGroup 6 0x210c06ac1a91c22193c32981c70e061a1c29d861f1fb6119c74085ed01a900169a8812b019e0fcc1ed81d503ae16ac0998c63073e00120ebcf57051a40c20ead0351ebe16ac01f813283973dec840876720e5070e0778893017f196c05f41bd9b0a03fa0d8c7130f9102ee05d81a880af1b2c5cb405580ae4b5a018c70910462064424874f10261e94899881f02da13c40ee85ef01b60c5c96b91572bd606249828d2f00aa160c2af8030803b03c406940038006007204dc003013500660018018835b000c1db40fd800603f20d5c00303f906a60018aee8297000c0a541a780060b7a0d2c003197d067e0018364832f000c1b1419580060d0a0c9c0030651064600182fe831b000c175418580060b520c1c0031ba506060018aa082fb000c9ef4175800607a20b4c0031649059e0018c0882cb000c55741618006316a0afc00317c1054e0018a7e829b000c581413780062bfa09ac0030299044e0018112825f000c529412580062ff2084c003021104560018afa81ef000c66640d780062b02062c00316d902fe10685c5036102b610082ce815300fc34b923a8147003c051408b81a6375c2458b1a808301041184077812e0a0c996405780ae00c62d6808b006201dc0d4873b0f06208413a8ec6814703d48b3885e8137180407b8207258a107411a80a32146426ca61407f800607ba03cc00f10bd019e31e83db007101460018a6c808b0e447a0403981a6014a013c00f0d49008e007870f02e100760938b25135a2c3a009c01700230d84007c027004600e4ad4807f0046197c0138039001e1ae418095a902c2019c32b865d01361c3c7f886a7042a04bc192825b20520d3c3ef827700a1003e01180392b521c3c00e922d0022004c00a916704b6003a00ec161004e0c7c32f80390da62c4c01183012b524ccc190801d0d0a3fc4a0f8a9d05c900e670c80230e42019c32e8657045a0f7c38786f10046197c013809b02c203bc10a86dd01ae02fc0a5830128be128400e8039008a01e414e8050808b02fc19086851a06502c5849275003e01141fb829b1c8e3cdc7978f25046e5572022c01f05c21e8c3ba8c63221610ec7bd40238d92019c32b865d00460114335406580de0d3a011d53100ca008c01380a91fe245dc10a40a981de01940b080270cbe0ea404388cb150d019603386570cba1a6c218804587be07ba011c2391c3208e40b080270cae197432f809b0e1e459c3a683c10d5608f419a874d008a008c03282148047008c0f586ab047a005c07b832d072e42a46cd81d1136a45ec1e5838b0e8a50d41eb8f6e808b008c00b922d2a8e004400a85c52986003a011c013004642a415c922c807350d4ad991bd048a26b436140278072386432f809b029e197432b822d02ca0f7c01c801d004e07bc00f80ef26220c04a2f804501a621bc3f588cb16f90116201828704f607c2013c65f0136053c32e8657045a007c378803926221a6c3878027044603cc16b93992086100c14b93ca807356b432f80810cba569c11e9167013600e40229399040a349a01cc65f0102195c32e95a701de08f42d483351fe2007404d803906aa4db4a9c953b029e0f6c1ff925f22fe02044658fc909b2142a01cc65f1fe2026c040840310de2934a9d814f19d60ebc7ae40278e1e1fcc9d295b902290076364870f003a1d3432f8026803b2ae40f68a4f0136007405481cf0cbe053c32e8657045a007c0b28aef07be29ec06d80ad05e629ec577870b06461eb489985e70b0a07fc8ab80db0f661d4434280d900de500c48993030f6e26842af80a7031a01c4ab184010b122b9401c40ad8152197432b822d02ca2bbc04d8b511b4204d2054c6f715da2ae4062878a803b2ae40af86570cba0f7c0b28aef14f608b432f809b03ae47443d987ad0ec644cc00e8197247e085c1228193232e03bc0b394dd02f900760af86570cba05945778a4f07be47443d98a7b062608b42f381250c8a007489280af179500768e887ad2266455c2c280db03ae1ecc3b181370fa21d443da870b111a4fb488391c11ad234640a985ad015a02a4197831b0f7a05a433686af04e60074317415f949e195c32e816515de08b404d819516662d448e18da116b604d6a638b3e825f19d4ac3823c824b197c54540b18bba02c205cc6050171045632e83b081fb06f400b40fb8e42005a07ad4c7002d03c6912801681930f8400b40a5822a13da047c5110d5501ce1c08d3480930aac1304043ab3e00bc1c9911e807b54c400b4033805e3b246338459171d005e36586d1002e17742f1803304d201cc021830f007a07bc30080170bc61774039804300660aa401e81ef011e0bb401980170bba178c021807312ee00f402488ee811f1b3436387ff06f901ce1858043802e00cc021803d03de007c30082d08087005c01985dd0bc6007c0218373036201cc040808f0cae133a047c0170066007c2ee80730bc6010c1b9820d06ea1c5417b8081090610446e08417061a06c424582a90602190c1928de503a2061400980952939010e019803d003e4b0c0f786d30e2a53a400b8033008601ce2ee85e30552007c040803d06d21b7c36981ef071e147c180830d277a26c41928073195a0ce4586843280ff085412d92948067005c2f180330da617740524073807a105420b80f080671b2c3688033002e00f4040830b060a) (ReplayFast.packedGroup 6 0x5403b80570032489494c944b0e420afc52d401b80820064912814f00fa036400f80d3003600ba020c077000a014c06c8019244a1c84020401580fa036402b8381067a00bc0328351077a150c00a80730486111a03ec34d244a0cfc029407780ee489400f80d901a621ba03bc019244a053c00f800f243e12fc261805702820ef4220807305ae3d6a02bc057003a54c202bc7130a5606e439082b1244a0064696801f00ae0d848c28d5f02f60b4c5414057801e553431c401f80ee015c00c80810e2603ec00f821300fe45048c9841d25861ae42e1810a80ef1c4c00c80fb0a56007c06494c701421b2c0a5809b258618046fc40578e26006429581bb003e015c00784ef282a107a02bc01901f601fc96082148033002400c922501a6015c18580d900ee014c31e81c880ef073c069807700fe10741a58fc880ef014c05a863d022e038c4cd811280331c4c390806f2a624bac1fc84030376026400c800f098612fc6af93e524da107c66e807e803301bc1fc840301324bac0dd95310e421c4c9128e51050e4e64375807d00ee196c3319443065a006203ec0572a6201bc2019225050e0fe425e80990e421c4c182807d0cb6198c23d8f870d92020c04780f303a5020e116926680fb1c840378403244a3944143871300ef357c8c286d5056a06548cf40759d0256bc15a40578e26489439086c10a5606ec02b830522220ed4069921f078a06b41be40578e2614ac0db81552a62015c004921f00ea12f407082a280eb0024389852b0d820c148889531243e003c02b81b702aa132c121848310de3f240798bac80af01bc02b406d82721d9201fc01d253e361400e803d070201b401f807502b638c48044075a93e36149c58b8b187214dc10987751e4227b47ce403f80da00741c0839b20b2415480d8f5d007e1402036c07500da007401e87870d4a01dc6c28a930616084c1cd8f65070201fc11f8f4b1e3e1dec280407780da3d8203ac06d1eca361400e86a515260ad401e8787070201d403b8e311e8901de549801d007a0e043238f4704263c742c18b8b1b4a3aec3bd8237047e01dc7934075803a00f42bc8d850d4a2a4c15a8f851e2e020c10992d91112184c820828500fd01b66c2801d070200fc03a806d02b62e2c1098f2080db11a41c0839b00da418a03ac01d0a5101b60548509042603b202ec1a7270e0602027c0c5015e042200ec04f003a0e7c02b405b854a0a5a02bc0090805013e027809901f24e62027c01d07b60e741cf838128b6005c4848105003d007600e80fb01d203641cf886e803b03a41ce839f001201fc961804f003a0362027c02f00a6013c2618012809f014453080b9039244bc5314033861a034a00ec3db003a3f24a938250803b0f6c83d9129012e43ba00cc00507f2026400c85510cb618d41ec92ef2aa20c4200cc005074a003c03f83df0cca03bc18786c90d9e09ec0b1808e801700cc072400981f601fc00480f50016107404d80eb00a603c41b5400b81fa007c14c8009070200bc6f080c907b6007405080571de90026369803d001201fc00b86d101fa14ac0dd80190016013c66e85230139013e03f8009007a03f407880170da214ac0dd80190016171c9618185009e0f6c14f8038809f01fc961801f001200f407e80170da214ac0dd80190016074c0588ac4803301fc109945d23260964079801f0ad20172005c01701e6337424185230066095a004c03d00fe530c00b80090e3201fc36985b90446018403e825f285a4b0c036400980fe530c1118d6f05de1b4c2658061285a36ca002c0052622002419d800118c50026081800529160e0402681072622033c1f99351001240e47ab8e8d24ae405a004c103000a03bc067804d044a232ca458381020e4c441f99351065e00247508e9f1d0639a42b585ab08761604a0287790eda1a1430e862d249e3a648db830f050e111a004c00501de040ca458381009a041c9a888cb0012002c00c8d9d221500269a8804f2042407480f8f4b0ad610ec3ad8d8b286e1dbc27a80090f9d013e9a88059071a006683092d11ec100361868e50800b0cec00080051eca00fc002800d26a2033c1f9903b07b601340278205048e0062027d0650b56483c099400d800a033c1f9903b1eca4d44832803f009a361421d876f0eee429485f8759009e0224048800d062a3eec6ac81a122d6006412488eb0df2047408d8442809f00147cc935120ca033c1f9903b0b56417c1ed83bb0772134c202905106ee013c8118fdd00b6418a024cf63209e41840148ea0800b0cec00080cf07e601349a880050092226c7af8205012e006412481870ece23ac0b78dd72096046c0fc87d48093001406783f3009a4d4402492491eae3d8c10280970032091c1248f1f11d605bc6eb811b03f21f547ad81cd0b0604fa024c005019e0fcc1ed804d26a211bc3c382ab08521dbc3ba90bf108601d4024903901aa4182024c46f035200fc15584290eee1d64006880d0ede42fc11b80490b9618740958187040a0a1c3308fac82570d748d3850680eb11bc01f82ab08521ddc3ac800d0eea210c3b790bf051a075c8278df70b560eec03a864f077213542f6844c800b033c1f983db26a21e1c002812b03aa071c7ab90d110821de46c28878838f00fc024853b026504ae3c38f6320724174830846f0556212c3b78775217e)))) (q (q (ReplayFast.packedGroup 6 0x29f40088a8100fe008c00f8a7a805300a403f406f83261caa02ec009000e3e5c3d59020809f29f4020801b24320c04556404d803a00ca014c07904b600a4342807d047e0024003804d009e3c2c2ce869100e6020402e80290d0a0024785859d000e1a44039808100ea0a64159897b043a046403788fb1f3501be004897b043a001c11d806e81030abc0d340738012419411d815c809f0134003821500fa01cc01486970d264c94040404d84aa01e403e900d00f201f405b8255083a013c043804d0492025c1bc89a71bad0206004914e80fb096c014868504c501e600a936100530054014407580123f7c11d8edc80e7002408691608053004c014406f9dba240c766406d893230fa032c17920c1013e0048ba5011a3f241c98395005e00148cd40298066019412a8223056203e4014801503d6013c17a82ef060a0884033c8cb0005013e02980b30012062a014c25b002a013c18680290332043c384830b0602000c0d9816b00da05fa014c015061a2a04027802916d648641808c58805300a400a830d1502013c4d684af03ba0c0462b83712419013e07b8125061a042406d804f018a57a43a581c106020582014c0150051019600482551f9100a600980288067001c10a402999263274004803309f213b427d8029191632645a2830725fe44440374033993a05140ee803b0e1246849268bf104b605140ee803b0e12468492681b48053327427d8b45061a472422f802e800f0054003824700fe0c041294007802e3f2401480330052001c03e4029801201fc123800700e60fac44d802f04a2492423681be800f00a468a8029000a4d4400383010a5a094c032821300ce56a405e8f87165a466a033c577000a4dd45d7406584b6001e026802900e601fc0cf818d0326084ca1e820b048e48b402682250aee00149a883a70386001c0d080c3042100a6109807300ce01fc0cf818d03260644105824700ea061c0d18dd700ee04a403286e500f20014040800900ee17142bc9439110202ec05281cb0052361444c40818196030c016407980f22c2c0404079809a00b4061803880eb0fac03a800501a60f6c10980670322067c0398971037901d6033819300e601e4143807701022c2c469804d00ea1b1408d40818d4a488a03cc6a503262a0a033c0730102024c03380d3062a01e2033c00d00cd00a68018e7d20223d1c01490148103003403b8325064e0c0412d808103a20b1c4678e368103066c0698095062a01f6039807981f60fe203bc2b51a76000a039c009007201dc1f9802f114a01e4039846d113501ce03988a5249101e603988a5249200e41ed81be80ef22947e44073914a00247e4809904c901be1f98fc880cf0c2402b40658596000c1648d3a807300e406c40579b0a000a024c04920c901060d48015026e010427d80648083014400d8015026e07740d48057029a42d440c874f0082019607c812e8083006c00a813703ba02bc91092330082035a02bc01b002a04dc0ee80170352003c38780372442045406b830d06020c2c09781650006053c0d28229251d010612d8152807303e4033801b802a048c01c81012442006c06080f9022213c400a8122807307b400a812302ea03e408887090036030441188150ebe13c40b682c122b6008e18580028037005435c81ed0036048c00b80f9022201e418581211ed2040200dc003024603e4088801b03d9007e00d84b105321a1407c8503025e044452089ad04b6290a00dc4fb053204e40c3814f1ebd000e00a800280330c34520400394b22a3c01c87090006061c00c8327002e0c0400f801b004607840b58057025a0efc01b91e102e201046e081c5190e029cadf81e680af0064180802303c200e40018187151e0adc0ac4041951e005c01b8a930962079a011c0190072000c1908a8f013e471a00dc01906022a3c01c8709000601040f080c702d61acc41188130f4a48a400d401f80320c0401c8003151e007c12d80228083471c27d93fc8047008c020815680471c2401180af238e037497084f10e96301c0e08bde8047078406381af1046039c0e08812803f00641808003064e005c01180a7015e02d41ad815703c200dc0b8801f035e060c99e83ad24a1008e00c830100722a3c00181d9064e005c011815703c205ac01b8a93003e06bc07394c9038208643c888130eba21143d38333031e15fc8ff82e880472a3c01c8003238e13ec01188190e9e4b846154023951e000c01c801700462a4c00c830125be096c020869708190106602921917b900e60018a8f0032096c0af813501b6061c0d581d924661d2c18081c102cd007e12d80188037096c0d740038032000c18681268007006c00f8019064e005c0018037801e05c2001c019151e00dc12d8002806f2a4c54784b1163d007e1868018803700641868019060205a45908b1502e6096c5874019951e2a1438692b50f66206c3a880f90622488400c801b090a208c0638d451859006e5478a8524424ad43d987d123a60eb400d84fb03ce02bc0cb401b824e05a48e08b1c80332a3c54280f924424ad43d9881b062200648ea80cc80332a3c542870d090a208c27d8c32802b0054037800908060fe404c92eb036e4894390801903624e640778893298600da00ad531003248940a7807d01b2007c020802f002a1afc01c40158082036400f801b10de) (ReplayFast.packedGroup 5 0x4400b94c3047e064400284a10532085400382af0f0e07dc3bb8735055a004c1cc801500a60a047bc834917a600840988e81078e00b2010c00500a60044848804908ba180c43088911e51004e00894c3047e004400b8005042a001c14c82af0f0e07dc3b78783055a004c173800700a6087c7db8f291f7609c47da4013802e001425082af055a00449a580150026074c13e8053009200641d1863d0b61007600882150616064a00bc017055a009200bc0ef003a005c02b8009228a004418f829903f61ddc3e0802f1616427a00ec017003700448064017803600bc00b8011042a001c3988e6f07b6034c29e819b034219041868191164d006e00b802f002200cc6c2800302a2359c1ed80d3061200440c88381002205446f880e507b6022a00bcd850012006c017801d0042011400b8e3080432c2c072401d802204ec88f80e4803700240088033003600bc650874902ed006e001802f003600440a8959f01c9006e00880330726010c0088ee3118604c417d8483295a4fa457240178a0a11e4339401180360074008833b01be004400d80270051004600b802b008e009c00d82130022000c8498021084e02b2015c01b0022006c10980170006361401382a50536007401e8381034e3fbc0f980ef07ee2dfc7968f351e36173434b835e804f006c00e80268053005c001803f017a232a00dc25500c2005c001802b002e002400d80030446084c014832704b600dc02d80310562005c0018a5f054a0b6c04292d92b822fd40bd919c806f0c041154031802e006c10980031bb20b6a014c01700523fba00dc00f003500ae9928d848037015c00bc03907b60a6400d83811bc2007406f801680470e0407f401b802e0c6403183db0532000419d801a802f0c2c0118017007e0e6c00e838100fe08fc961802b001e00545619431165a05f43858473252e017411782270476580a015c01700460e6c03f823f0426007480d8f9120aa3d74101856517ca336a011c039002e0e0414c83db01fd005e00a8016803f00bc00dc0f31bc1005e00b927d002e00bc18780d300a6004c14a80b3067e0cf4259830b00523de200bc30b005201fc00b807105fa0e2402f92c300f6004c02880b9039200ac535401980a209f45c9878b0d322eaa00bc255002e100a008c25b002a004400c801b061a013c528401b809a010400d8321002226b418080a322ea010400d8011156248641868a548033010400d8715002e0e0453588a1003e29bc00c8037006229a200fc01b008229ac450838100464b241848003003e2992011c5ef135e363406d85ef234234bc0c488130abe165489987a500aa455a008c0150012)) (q (ReplayFast.packedGroup 4 0xa400d872500220854003803b20421bb435486951a6d00a600982990002008401a8b1303f6006c3bb87351aae3bca005c725006a000c8088ee91fd601647559329015611cc92a800a804f00d4009829900422c4c0fd87710e520034000959f2ae210f4810401b802e008400680010702000c0088215133a010c2c8948527b209344438e50801b008400080130532004410a800705160004010806480173f34711900280030044019800b00360f6c01a8013053210ec3bb87c10ede1e0c00b80010f9a0fa4013804b001a0904068807f0112026411f931f1f5d009e00580288037002c01080268017002c010801a80530084017847900a5002e0088215000e005c010801300060acc1f5800b2b3e55c40a186910541002e0098021053203fc00b8011042a004c159802105320e040798737001600ba013c105002500960088215002601fc0cf820b298602fa000c001002d00860818016803300440364017800601dc009830b001e004400e8214802b001c00a81930031004e01280670007004c0018637002e003c92740038026000c00b811f1b09004e00482af00260044352821506160076003806e80270c2c00e8011042a0abc156829900fe063400983032696004400b94c3000a0854003823f0022014c02488611e523eec8af8fb08027) (q (ReplayFast.packedGroup 3 0xc1f58076800b004410a8007001a0014043800e801b00240068381002208540038013053200840fa87770f82000488f933f005d00360068011042a004c14c80010006521412385e8801f0ea452f400d80420004008911f00260a6400f400b800e297c322830b001e0052000c0090042004410a800b0066000400c8bf914bd002e0058017001a0f6c0098011042a006c02594670612051c161819300d5006e010886f0019002e00d8017001a0f6c0098011042a001c005804b28ce0c240ce827f032606440a48a5f09820072005c021001a567c0108011074a00340098299002e00040108035162607ec3b780270016) (ReplayFast.packedGroup 2 0x4803900260a641ed8005004600141ed80030022001c10a8001290a096c00882150026561400e4001802200040098299162600cc2a681f71bc21dc473d8e771ce21ca403440078022004c250800700160852002c007001a0fcc0088215000a000c09e834700260c2c0124007801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33669 : (runProg 6 (evenMask 217) (s33669,get4 s33669 0) p33669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h28 h40 h76 h82 h84 h86 h88 h92 h94 h104 h106 h110 h116 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z7755 u110 110),(R u1 Z3 1)⟩,⟨(R (R Z939 u17 17) u20 20),Z4814,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z1975 u110 110),Z5521,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z2852 127),(R (R Z6635 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u84 Z179 84),Z4006,(R Z7852 u116 116),(R u84 Z179 84)⟩,⟨Z1265,(R (R Z4964 u12 12) u76 76),Z1265,Z1265⟩,⟨Z2214,Z5748,Z2214,Z2214⟩,⟨(R u127 Z3063 127),Z6848,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4278 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5052 u12 12) u76 76),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2369 u62 62),Z6032,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u127 Z3263 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4596 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1818,(R Z5334 u86 86),Z1818,Z1818⟩,⟨(R u49 Z2597 49),Z6342,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,Z7353,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R (R Z7780 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R Z1045 u17 17),Z4860,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2029,Z5548,Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z6660 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4059 u12 12) u76 76) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1297 18),(R (R Z4988 u12 12) u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2242,(R Z5789 u106 106),Z2242,Z2242⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6867 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4370,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,Z5110,Z1606,Z1606⟩,⟨Z2477,Z6078,Z2477,Z2477⟩,⟨(R u127 Z3300 127),Z7063,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4652 u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5366 u86 86) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2670 u20 20),Z6442,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3582,Z7422,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R Z7808 u110 110),(R u1 Z44 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z4905 u12 12) u76 76) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),Z5598,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),Z6726,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z277,(R (R Z4098 u12 12) u76 76),Z277,Z277⟩,⟨Z1355,(R (R Z5009 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2276,(R Z5844 u106 106),Z2276,Z2276⟩,⟨(R u127 Z3164 127),Z6896,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4456,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1735,Z5152,Z1735,Z1735⟩,⟨(R u113 Z2526 113),Z6136,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7132,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4733 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1900,(R Z5384 u86 86),Z1900,Z1900⟩,⟨(R u113 Z2744 113),Z6562,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,Z7481,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u65 Z117 65)⟩,⟨(R u88 Z1216 88),(R (R (R Z4943 u12 12) u76 76) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2148,Z5714,Z2148,Z2148⟩,⟨Z3006,(R (R Z6786 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z315 15),Z4158,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R (R (R Z5029 u12 12) u76 76) u106 106),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2340,Z5979,Z2340,Z2340⟩,⟨(R u63 Z3244 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4506,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1787,Z5179,Z1787,Z1787⟩,⟨(R u49 Z2543 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3455,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z786 79),(R Z4761 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,Z5428,Z1931,Z1931⟩,⟨(R u126 Z2793 126),Z6598,(R u126 Z2793 126),(R u126 Z2793 126)⟩,⟨Z3683,(R Z7630 u116 116),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R Z7760 u116 116),(R u1 Z8 1)⟩,⟨(R u84 Z949 84),Z4818,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1990,Z5529,Z1990,Z1990⟩,⟨Z2870,(R (R (R Z6641 u40 40) u104 104) u116 116),Z2870,Z2870⟩⟩,⟨⟨Z194,Z4018,Z194,Z194⟩,⟨Z1274,(R (R Z4970 u12 12) u76 76),Z1274,Z1274⟩,⟨Z2223,Z5758,Z2223,Z2223⟩,⟨(R u28 Z3075 28),(R Z6853 u116 116),(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4294 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1538 94),(R Z5079 u86 86),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2401,Z6044,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7027 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z680,Z4606,Z680,Z680⟩,⟨Z1826,(R Z5341 u86 86),Z1826,Z1826⟩,⟨(R u113 Z2632 113),Z6411,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,(R (R Z7363 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R Z7788 u116 116),(R u65 Z31 65)⟩,⟨Z1065,Z4874,Z1065,Z1065⟩,⟨Z2095,Z5556,Z2095,Z2095⟩,⟨(R u49 Z2929 49),(R Z6674 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z249,(R (R Z4066 u12 12) u76 76),Z249,Z249⟩,⟨(R u28 Z1304 28),(R (R Z4993 u12 12) u76 76),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2247,Z5807,Z2247,Z2247⟩,⟨(R (R Z3123 u92 92) u116 116),Z6873,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4402,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1659,Z5128,Z1659,Z1659⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6086 u110 110),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3320,(R (R Z7075 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R Z4660 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5370 u86 86),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2700,Z6540,Z2700,Z2700⟩,⟨Z3595,(R (R Z7454 u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R (R Z7818 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u88 Z1158 88),(R (R Z4910 u12 12) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,Z5660,Z2135,Z2135⟩,⟨Z2981,Z6738,Z2981,Z2981⟩⟩,⟨⟨Z288,(R (R Z4107 u12 12) u76 76),Z288,Z288⟩,⟨Z1382,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1382,Z1382⟩,⟨(R (R Z2291 u76 76) u106 106),Z5863,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u126 (R u94 Z3210 94) 126),Z6917,(R u126 (R u94 Z3210 94) 126),(R u126 (R u94 Z3210 94) 126)⟩⟩,⟨⟨Z502,Z4474,Z502,Z502⟩,⟨Z1751,Z5159,Z1751,Z1751⟩,⟨(R u113 Z2530 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7136,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4740 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1907,(R Z5388 u86 86),Z1907,Z1907⟩,⟨Z2756,Z6570,Z2756,Z2756⟩,⟨Z3645,(R Z7486 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,Z7835,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z4947 u12 12) u76 76) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2152,Z5721,Z2152,Z2152⟩,⟨(R u63 Z3024 63),(R (R Z6811 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4170,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1468 u30 30),(R (R (R Z5036 u12 12) u76 76) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2345 u110 110),Z5998,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3250 127),Z6999,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4522,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1796,Z5187,Z1796,Z1796⟩,⟨(R u49 Z2547 49),Z6276,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,(R Z7159 u110 110),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z794 79),(R Z4784 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1941,(R Z5457 u106 106),Z1941,Z1941⟩,⟨(R u63 Z2808 63),(R (R Z6604 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3697,Z7736,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7766 u116 116),(R u65 Z19 65)⟩,⟨Z969,Z4823,Z969,Z969⟩,⟨Z2015,(R Z5535 u106 106),Z2015,Z2015⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6645 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z4030,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1283,(R (R Z4976 u12 12) u76 76),Z1283,Z1283⟩,⟨Z2230,(R Z5771 u106 106),Z2230,Z2230⟩,⟨(R u28 Z3086 28),Z6858,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u88 Z393 88),Z4320,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5092,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6064,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7031 u110 110) u116 116),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z693,(R Z4624 u106 106),Z693,Z693⟩,⟨Z1833,(R (R Z5345 u86 86) u106 106),Z1833,Z1833⟩,⟨(R u113 Z2636 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,(R (R Z7378 u40 40) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3797,(R (R Z7797 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R Z1074 u86 86),(R Z4884 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2105,Z5563,Z2105,Z2105⟩,⟨(R u113 Z2940 113),(R Z6696 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z262,(R (R Z4076 u12 12) u76 76),Z262,Z262⟩,⟨Z1324,(R (R Z5000 u12 12) u76 76),Z1324,Z1324⟩,⟨Z2254,Z5814,Z2254,Z2254⟩,⟨(R u63 Z3139 63),(R Z6880 u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4426,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),Z6094,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R (R Z7100 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,(R (R Z5375 u86 86) u106 106),Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z6546,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,(R (R Z7468 u40 40) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3841,(R (R Z7822 u40 40) u104 104),(R Z87 u82 82)⟩,⟨(R u88 Z1165 88),(R (R Z4917 u12 12) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2140,Z5683,Z2140,Z2140⟩,⟨Z2989,Z6742,Z2989,Z2989⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4114 u12 12) u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1389 u92 92),(R (R Z5019 u12 12) u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2295,Z5918,Z2295,Z2295⟩,⟨(R u126 (R u94 Z3218 94) 126),Z6936,(R u126 (R u94 Z3218 94) 126),(R u126 (R u94 Z3218 94) 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4488 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1760 u106 106),(R Z5165 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2534 113),(R Z6155 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z7141 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4746 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,(R (R Z5398 u86 86) u106 106),Z1918,Z1918⟩,⟨(R Z2775 u62 62),(R (R Z6576 u40 40) u104 104),(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3658,(R (R Z7605 u40 40) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R Z7839 u110 110),Z141⟩,⟨Z1239,(R (R Z4952 u12 12) u76 76),Z1239,Z1239⟩,⟨Z2156,Z5729,Z2156,Z2156⟩,⟨(R u127 Z3045 127),Z6839,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4180,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1479 94),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2352,Z6006,Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z7006 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4542,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1800,(R Z5317 u86 86),Z1800,Z1800⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6298,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3489,(R Z7164 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4789 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1956,Z5471,Z1956,Z1956⟩,⟨(R u63 Z2826 63),Z6622,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,Z7743,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R (R Z7776 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z1025,Z4851,Z1025,Z1025⟩,⟨(R Z2024 u104 104),Z5539,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2900 88),(R (R Z6650 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1288,(R (R Z4982 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2237,Z5781,Z2237,Z2237⟩,⟨Z3092,(R (R Z6863 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z414 1),Z4348,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5105,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6072,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7035 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4634,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1846,(R Z5354 u86 86),Z1846,Z1846⟩,⟨Z2658,(R Z6434 u110 110),Z2658,Z2658⟩,⟨Z3555,(R (R Z7382 u40 40) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R (R Z7801 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z1086,Z4895,Z1086,Z1086⟩,⟨Z2121,Z5577,Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6713,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z269,(R (R Z4086 u12 12) u76 76),Z269,Z269⟩,⟨(R u28 Z1343 28),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2264 u12 12),Z5829,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6886,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z478,(R Z4442 u106 106),Z478,Z478⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5145,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2516 49),Z6118,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3341,Z7105,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z743 79),Z4710,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,(R Z5379 u86 86),Z1894,Z1894⟩,⟨(R u113 Z2733 113),(R Z6554 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R (R Z7472 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,(R (R Z7826 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1181,(R (R (R Z4938 u12 12) u76 76) u86 86),Z1181,Z1181⟩,⟨Z2144,Z5703,Z2144,Z2144⟩,⟨Z2995,Z6746,Z2995,Z2995⟩⟩,⟨⟨Z300,Z4142,Z300,Z300⟩,⟨(R u28 Z1395 28),(R (R Z5024 u12 12) u76 76),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2318,Z5959,Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R Z6942 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,(R Z5173 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z6166,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z7149 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),Z4754,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z5421,Z1923,Z1923⟩,⟨(R Z2779 u62 62),(R Z6586 u110 110),(R Z2779 u62 62),(R Z2779 u62 62)⟩,⟨Z3666,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z3986 u86 86),(R Z7846 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1257 u17 17),(R (R Z4957 u12 12) u76 76),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2198,Z5740,Z2198,Z2198⟩,⟨(R u127 Z3056 127),(R Z6844 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z349,(R Z4268 u86 86),Z349,Z349⟩,⟨Z1491,(R (R Z5047 u12 12) u76 76),Z1491,Z1491⟩,⟨Z2359,(R Z6019 u116 116),Z2359,Z2359⟩,⟨(R u127 Z3258 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4578,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,(R Z5329 u86 86),Z1813,Z1813⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6323 u40 40) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3496,(R Z7169 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z4795 u86 86),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5490 u106 106),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u127 Z2846 127),(R (R Z6630 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3726,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,Z7757,(R u1 Z4 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z4815,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5522,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2855,(R (R Z6636 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u84 Z183 84),Z4010,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1267,(R (R Z4966 u12 12) u76 76),Z1267,Z1267⟩,⟨Z2217,Z5750,Z2217,Z2217⟩,⟨Z3068,(R (R Z6849 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4282 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1532 94),(R (R Z5054 u12 12) u76 76),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2370,Z6040,Z2370,Z2370⟩,⟨(R u63 Z3269 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4600,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1820,(R Z5335 u86 86),Z1820,Z1820⟩,⟨(R u49 Z2598 49),Z6344,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,(R (R Z7355 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R (R Z7781 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z1046 u17 17),(R Z4861 u106 106),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2083,(R Z5552 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z6666,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4060 u12 12) u76 76) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,(R (R Z4989 u12 12) u76 76),Z1298,Z1298⟩,⟨Z2243,(R Z5796 u106 106),Z2243,Z2243⟩,⟨(R Z3120 u92 92),(R (R Z6868 u40 40) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z4374,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5111,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2478 u40 40),Z6080,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3317,Z7067,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z714 94),(R Z4654 u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1866 u104 104),(R Z5367 u86 86),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2671 u20 20),Z6446,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3585,(R (R Z7446 u40 40) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3823,(R Z7813 u110 110),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1153 u24 24),(R (R Z4906 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),(R Z5610 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,(R Z6727 u110 110),Z2961,Z2961⟩⟩,⟨⟨Z282,(R (R Z4100 u12 12) u76 76),Z282,Z282⟩,⟨Z1356,(R (R Z5010 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2285,(R Z5845 u106 106),Z2285,Z2285⟩,⟨(R u127 Z3165 127),(R Z6897 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z484,Z4460,Z484,Z484⟩,⟨Z1736,Z5153,Z1736,Z1736⟩,⟨(R u113 Z2527 113),Z6138,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7133 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4735 u12 12) u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1901,(R Z5385 u86 86),Z1901,Z1901⟩,⟨(R u113 Z2745 113),Z6564,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,(R (R Z7483 u110 110) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u65 Z118 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z4944 u12 12) u76 76) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2149,Z5715,Z2149,Z2149⟩,⟨(R u126 Z3009 126),Z6788,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u15 Z317 15),Z4160,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),(R (R Z5030 u12 12) u76 76),(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨(R Z2342 u110 110),Z5990,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3247 63),Z6996,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4514,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1788,Z5180,Z1788,Z1788⟩,⟨(R u49 Z2544 49),(R (R Z6267 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R (R Z7156 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z788 79),Z4764,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1932,Z5435,Z1932,Z1932⟩,⟨(R u126 Z2796 126),Z6600,(R u126 Z2796 126),(R u126 Z2796 126)⟩,⟨Z3684,(R Z7631 u116 116),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,Z7761,(R u1 Z9 1)⟩,⟨(R u84 Z950 84),(R Z4819 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1998 u40 40),Z5532,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2880 u40 40),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4022 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1277,(R (R (R Z4972 u12 12) u76 76) u106 106),Z1277,Z1277⟩,⟨Z2224,Z5759,Z2224,Z2224⟩,⟨(R u28 Z3080 28),Z6854,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4296 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R (R Z5081 u86 86) u106 106),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6050,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7028 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z686,Z4608,Z686,Z686⟩,⟨Z1827,(R Z5342 u86 86),Z1827,Z1827⟩,⟨(R u113 Z2633 113),Z6414,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,Z7369,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,Z7789,(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),(R Z4876 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2096,(R Z5559 u106 106),Z2096,Z2096⟩,⟨(R u49 Z2930 49),Z6688,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z251,(R (R Z4070 u12 12) u76 76),Z251,Z251⟩,⟨(R u18 Z1308 18),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2248,Z5809,Z2248,Z2248⟩,⟨Z3124,(R Z6875 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4404,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6088 u110 110),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3321,Z7080,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z728 15),(R Z4664 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5371 u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2706 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,Z7459,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R (R (R Z7819 u40 40) u104 104) u110 110),(R u65 Z66 65)⟩,⟨(R u88 Z1159 88),(R (R Z4911 u12 12) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2137,Z5661,Z2137,Z2137⟩,⟨(R Z2986 u62 62),Z6739,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z291,(R (R Z4108 u12 12) u76 76),Z291,Z291⟩,⟨Z1383,(R (R Z5015 u12 12) u76 76),Z1383,Z1383⟩,⟨(R (R Z2292 u76 76) u106 106),Z5864,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u126 (R u94 Z3212 94) 126),(R (R Z6925 u40 40) u104 104),(R u126 (R u94 Z3212 94) 126),(R u126 (R u94 Z3212 94) 126)⟩⟩,⟨⟨(R Z506 u76 76),Z4478,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1754,Z5160,Z1754,Z1754⟩,⟨(R u113 Z2531 113),Z6146,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R Z7138 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4741 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,(R (R Z5390 u86 86) u106 106),Z1911,Z1911⟩,⟨Z2757,Z6572,Z2757,Z2757⟩,⟨Z3647,(R (R Z7590 u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,Z7836,(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R (R (R Z4948 u12 12) u76 76) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2153,(R Z5725 u106 106),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R Z6815 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4172,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1470 u30 30),(R (R (R Z5037 u12 12) u76 76) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2347,(R (R Z6002 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4526 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1797,Z5188,Z1797,Z1797⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6280 u110 110),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3465,Z7161,Z3465,Z3465⟩⟩,⟨⟨(R Z810 u76 76),(R Z4785 u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1942,Z5461,Z1942,Z1942⟩,⟨(R u63 Z2811 63),Z6608,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3701,Z7739,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7767 u116 116),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4839,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2016,Z5536,Z2016,Z2016⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6646 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1285,(R (R Z4977 u12 12) u76 76),Z1285,Z1285⟩,⟨Z2231,(R Z5772 u106 106),Z2231,Z2231⟩,⟨(R u28 Z3087 28),(R Z6859 u110 110),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u88 Z396 88),Z4336,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5098,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6066,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7032 u110 110),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4628,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1834,(R Z5348 u86 86),Z1834,Z1834⟩,⟨(R Z2645 u116 116),(R (R Z6423 u40 40) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3542,(R (R (R Z7379 u40 40) u104 104) u110 110),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R (R Z7798 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z1075,(R Z4885 u106 106),Z1075,Z1075⟩,⟨Z2107,(R Z5567 u106 106),Z2107,Z2107⟩,⟨(R u113 Z2943 113),(R Z6702 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z263,(R (R Z4078 u12 12) u76 76),Z263,Z263⟩,⟨(R u94 Z1333 94),(R (R Z5002 u12 12) u76 76),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2256,(R Z5818 u106 106),Z2256,Z2256⟩,⟨(R u63 Z3140 63),(R Z6881 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,Z4432,Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),Z6096,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,Z7101,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z739 15),Z4694,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1886,(R Z5376 u86 86),Z1886,Z1886⟩,⟨(R u113 Z2727 113),Z6548,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,(R (R Z7469 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3842,(R (R (R Z7823 u40 40) u104 104) u110 110),Z88⟩,⟨Z1167,(R (R Z4918 u12 12) u76 76),Z1167,Z1167⟩,⟨Z2141,(R Z5688 u106 106),Z2141,Z2141⟩,⟨(R Z2990 u62 62),Z6743,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4116 u12 12) u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1390 u92 92),(R (R Z5021 u12 12) u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2300,Z5954,Z2300,Z2300⟩,⟨(R u126 (R u94 Z3221 94) 126),Z6937,(R u126 (R u94 Z3221 94) 126),(R u126 (R u94 Z3221 94) 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4490,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1761,Z5166,Z1761,Z1761⟩,⟨(R u113 Z2535 113),(R Z6158 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,(R Z7142 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z758,(R (R Z4747 u12 12) u76 76),Z758,Z758⟩,⟨Z1919,(R (R Z5399 u86 86) u106 106),Z1919,Z1919⟩,⟨Z2776,Z6578,Z2776,Z2776⟩,⟨Z3661,(R (R Z7612 u40 40) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z3974 u12 12) u76 76),(R Z7840 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨Z1242,(R (R Z4953 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2189,(R Z5733 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4182,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1480 94),(R (R Z5042 u12 12) u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2353,Z6010,Z2353,Z2353⟩,⟨(R u127 Z3255 127),Z7007,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4554,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,(R Z5318 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2572 113),Z6314,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3491,Z7165,Z3491,Z3491⟩⟩,⟨⟨(R u18 Z881 18),(R Z4790 u86 86),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨Z1957,Z5482,Z1957,Z1957⟩,⟨(R u127 Z2834 127),Z6624,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3718,(R (R Z7748 u40 40) u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R (R Z7777 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z1027,Z4855,Z1027,Z1027⟩,⟨(R Z2025 u104 104),Z5543,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6651 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4040,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 (R u18 Z1290 18) 28),(R (R Z4983 u12 12) u76 76),(R u28 (R u18 Z1290 18) 28),(R u28 (R u18 Z1290 18) 28)⟩,⟨Z2238,Z5783,Z2238,Z2238⟩,⟨Z3100,(R (R Z6864 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z415 1),Z4352,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5106,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,(R (R Z6074 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u127 Z3297 127),Z7055,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4636,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1848,(R Z5363 u86 86),Z1848,Z1848⟩,⟨Z2659,(R Z6436 u110 110),Z2659,Z2659⟩,⟨Z3560,Z7390,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3813,(R (R Z7802 u40 40) u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1095 18),Z4898,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2122,Z5581,Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6721,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z270,(R (R Z4088 u12 12) u76 76),Z270,Z270⟩,⟨(R u28 Z1344 28),(R (R Z5006 u12 12) u76 76),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2267 u12 12),Z5832,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6891,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4444 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1712,Z5148,Z1712,Z1712⟩,⟨(R u49 Z2518 49),Z6130,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z7128,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),Z4712,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,(R Z5380 u86 86),Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R Z6555 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R (R Z7473 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,(R (R (R (R Z7827 u40 40) u104 104) u110 110) u116 116),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z4939 u12 12) u76 76) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2145,Z5705,Z2145,Z2145⟩,⟨(R u126 Z2998 126),Z6747,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u15 Z308 15),Z4146,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1398 28),(R (R Z5025 u12 12) u76 76),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2319,Z5968,Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4498,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1770,(R Z5174 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2540 113),Z6244,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R (R Z7152 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z766 15),Z4757,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,Z5422,Z1924,Z1924⟩,⟨(R u126 Z2781 126),(R Z6588 u110 110),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3670,(R (R Z7616 u40 40) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3994,(R Z7847 u116 116),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1259 u17 17),(R (R (R Z4959 u12 12) u76 76) u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2203,Z5743,Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R Z6845 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R Z4270 u86 86),Z353,Z353⟩,⟨Z1499,(R (R Z5048 u12 12) u76 76),Z1499,Z1499⟩,⟨Z2361,Z6022,Z2361,Z2361⟩,⟨(R u127 Z3259 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4580,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,(R Z5330 u86 86),Z1814,Z1814⟩,⟨Z2594,(R (R Z6324 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3498,(R Z7170 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z4797 u86 86),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5504,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u127 Z2847 127),(R (R Z6631 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3729,(R (R Z7752 u40 40) u104 104),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7758,(R u1 Z5 1)⟩,⟨(R (R Z941 u17 17) u20 20),Z4816,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1977,Z5524,Z1977,Z1977⟩,⟨Z2859,(R (R (R Z6639 u40 40) u104 104) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u84 Z186 84),Z4014,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1268,(R (R Z4968 u12 12) u76 76),Z1268,Z1268⟩,⟨Z2218,(R Z5754 u106 106),Z2218,Z2218⟩,⟨Z3071,Z6851,Z3071,Z3071⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4286 u86 86) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5077 u86 86),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2372 u62 62),Z6042,(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨(R u63 Z3270 63),(R Z7023 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,Z4602,Z669,Z669⟩,⟨Z1821,(R Z5336 u86 86),Z1821,Z1821⟩,⟨(R u49 Z2609 49),Z6346,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3524,Z7357,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3769,Z7786,(R u65 Z29 65)⟩,⟨(R Z1048 u17 17),Z4866,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2084,Z5554,Z2084,Z2084⟩,⟨(R u49 Z2926 49),Z6670,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z244,(R (R Z4062 u12 12) u76 76),Z244,Z244⟩,⟨(R u28 (R u18 Z1302 18) 28),(R (R Z4991 u12 12) u76 76),(R u28 (R u18 Z1302 18) 28),(R u28 (R u18 Z1302 18) 28)⟩,⟨Z2244,(R Z5797 u106 106),Z2244,Z2244⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6870 u110 110),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5112,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R Z2479 u40 40),Z6082,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3318,Z7069,Z3318,Z3318⟩⟩,⟨⟨(R Z719 u110 110),(R Z4656 u106 106),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5368 u86 86),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2672 u20 20),Z6534,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3589,Z7448,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R Z7815 u116 116),(R u65 Z62 65)⟩,⟨(R Z1154 u24 24),(R (R Z4907 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z5615,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R Z6728 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z284,(R (R Z4104 u12 12) u76 76),Z284,Z284⟩,⟨Z1361,(R (R Z5012 u12 12) u76 76),Z1361,Z1361⟩,⟨(R Z2289 u106 106),(R Z5847 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3166 127),(R Z6898 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4462,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1737,Z5155,Z1737,Z1737⟩,⟨(R u113 Z2528 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z7134 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4737 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1905,(R Z5386 u86 86),Z1905,Z1905⟩,⟨Z2750,Z6566,Z2750,Z2750⟩,⟨Z3642,(R Z7484 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R (R Z7832 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R (R Z4945 u12 12) u76 76) u86 86) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2150,(R Z5718 u106 106),Z2150,Z2150⟩,⟨(R Z3015 u106 106),(R Z6790 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4162 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R (R Z5031 u12 12) u76 76),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨(R Z2343 u110 110),Z5994,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3248 127),(R Z6997 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4518,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1789,Z5183,Z1789,Z1789⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6268 u40 40) u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3458,(R (R Z7157 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z792 79),Z4765,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1933,(R Z5436 u106 106),Z1933,Z1933⟩,⟨(R Z2802 u86 86),(R (R Z6602 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3686,Z7733,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3747,Z7762,(R u1 Z12 1)⟩,⟨(R u84 Z951 84),Z4821,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2001 u40 40),Z5533,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2881 u24 24),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4024 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1280,(R (R Z4973 u12 12) u76 76),Z1280,Z1280⟩,⟨Z2225,(R Z5768 u106 106),Z2225,Z2225⟩,⟨(R u28 Z3084 28),(R (R Z6856 u40 40) u104 104),(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨Z390,(R Z4298 u86 86),Z390,Z390⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5084 u86 86),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6052,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),Z7029,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,Z4612,Z689,Z689⟩,⟨Z1828,(R Z5343 u86 86),Z1828,Z1828⟩,⟨(R u113 Z2634 113),Z6416,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3531,(R (R Z7370 u40 40) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R Z7794 u116 116),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),Z4878,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2099,Z5561,Z2099,Z2099⟩,⟨(R u49 Z2932 49),(R (R Z6690 u110 110) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z258,(R (R Z4072 u12 12) u76 76),Z258,Z258⟩,⟨(R u94 Z1320 94),(R (R Z4998 u12 12) u76 76),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2250,Z5811,Z2250,Z2250⟩,⟨(R u63 Z3136 63),Z6876,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4406,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5134,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2505 u104 104),(R Z6090 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3324,Z7097,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),Z4676,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,(R Z5373 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R (R Z7461 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z68 65)⟩,⟨(R u88 Z1161 88),(R (R Z4912 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2138,Z5668,Z2138,Z2138⟩,⟨(R Z2987 u62 62),Z6740,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4110 u12 12) u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1387,(R (R Z5017 u12 12) u76 76),Z1387,Z1387⟩,⟨(R Z2293 u76 76),Z5869,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3214 126),Z6927,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4482,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1757,Z5161,Z1757,Z1757⟩,⟨(R u113 Z2532 113),Z6150,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,Z7139,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4742 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,(R Z5392 u86 86),Z1912,Z1912⟩,⟨Z2769,(R (R Z6574 u40 40) u104 104),Z2769,Z2769⟩,⟨Z3649,Z7595,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R (R Z7837 u110 110) u116 116),(R u65 Z130 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z4949 u12 12) u76 76) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2154,Z5727,Z2154,Z2154⟩,⟨(R u63 Z3030 63),Z6816,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4174,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1471 u30 30),(R (R (R Z5038 u12 12) u76 76) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2349,(R (R Z6003 u40 40) u104 104),Z2349,Z2349⟩,⟨(R u127 Z3252 127),Z7003,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4534,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1798,Z5190,Z1798,Z1798⟩,⟨(R u49 Z2549 49),Z6288,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,Z7162,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4786 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1943,Z5464,Z1943,Z1943⟩,⟨(R u63 Z2814 63),(R Z6616 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,(R (R Z7741 u40 40) u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7768,(R u65 Z21 65)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R Z4842 u106 106),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z2019,Z5537,Z2019,Z2019⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6647 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1286,(R (R Z4980 u12 12) u76 76),Z1286,Z1286⟩,⟨Z2235,Z5777,Z2235,Z2235⟩,⟨(R u28 Z3089 28),(R Z6860 u116 116),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R Z401 u104 104),Z4340,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5103,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6068,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7033 u110 110),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4630,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1838,(R Z5350 u86 86),Z1838,Z1838⟩,⟨Z2652,Z6426,Z2652,Z2652⟩,⟨Z3543,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3800,(R (R (R Z7799 u40 40) u104 104) u110 110),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1082 18),(R Z4887 u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2108,(R Z5568 u106 106),Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R Z6706 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z267,(R (R Z4080 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5003 u12 12) u76 76),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2259,(R Z5819 u106 106),Z2259,Z2259⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6882 u116 116),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z459,Z4436,Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5143,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z6108,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,Z7102,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1892,(R Z5377 u86 86),Z1892,Z1892⟩,⟨(R u113 Z2731 113),Z6550,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,(R (R (R Z7470 u40 40) u104 104) u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u1 Z90 1)⟩,⟨Z1168,(R (R Z4919 u12 12) u76 76),Z1168,Z1168⟩,⟨Z2142,(R Z5689 u106 106),Z2142,Z2142⟩,⟨(R Z2991 u62 62),(R Z6744 u110 110),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4126 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1392 u92 92),(R (R (R Z5022 u12 12) u76 76) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2303,Z5956,Z2303,Z2303⟩,⟨(R u126 (R Z3224 u110 110) 126),(R (R Z6939 u40 40) u104 104),(R u126 (R Z3224 u110 110) 126),(R u126 (R Z3224 u110 110) 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4492,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1762 u106 106),Z5168,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2536 113),(R Z6159 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,Z7143,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4748 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,(R (R Z5401 u86 86) u106 106),Z1920,Z1920⟩,⟨(R Z2777 u62 62),Z6580,(R Z2777 u62 62),(R Z2777 u62 62)⟩,⟨Z3663,(R (R Z7613 u40 40) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3976 u12 12) u76 76),(R (R Z7843 u110 110) u116 116),(R Z164 u20 20)⟩,⟨Z1254,(R (R Z4955 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2191,(R Z5734 u106 106),Z2191,Z2191⟩,⟨(R u127 Z3050 127),Z6842,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4258 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1481 94),(R (R Z5043 u12 12) u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2355,(R Z6014 u110 110),Z2355,Z2355⟩,⟨(R u127 Z3256 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4558,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,(R Z5319 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2573 113),Z6318,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,Z7166,Z3493,Z3493⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R Z4791 u86 86),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨Z1960,Z5483,Z1960,Z1960⟩,⟨(R u127 Z2837 127),Z6626,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3719,(R (R Z7749 u40 40) u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R (R (R Z7778 u40 40) u104 104) u110 110),(R u65 Z25 65)⟩,⟨Z1038,Z4856,Z1038,Z1038⟩,⟨(R Z2027 u104 104),Z5546,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R (R Z6652 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4052 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1292 28),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2240,Z5784,Z2240,Z2240⟩,⟨Z3109,(R (R (R Z6865 u40 40) u104 104) u110 110),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z424 1),Z4356,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5107,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2475 u40 40),(R (R Z6075 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3298 127),Z7058,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z708,Z4638,Z708,Z708⟩,⟨Z1853,(R Z5364 u86 86),Z1853,Z1853⟩,⟨Z2664,(R Z6438 u116 116),Z2664,Z2664⟩,⟨Z3561,Z7391,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3814,(R Z7804 u110 110),(R u1 Z42 1)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4899,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2125,Z5589,Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6722,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z272,(R (R Z4092 u12 12) u76 76),Z272,Z272⟩,⟨(R u28 Z1349 28),(R (R Z5007 u12 12) u76 76),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2273,(R Z5838 u106 106),Z2273,Z2273⟩,⟨(R u127 Z3162 127),Z6892,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4446,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1723,Z5149,Z1723,Z1723⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6131,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3352,(R (R Z7130 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),Z4716,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,(R Z5382 u86 86),Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R Z6556 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,(R Z7479 u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R (R (R Z7828 u40 40) u104 104) u110 110),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z4941 u12 12) u76 76) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2146,(R Z5710 u106 106),Z2146,Z2146⟩,⟨(R u126 Z3002 126),(R (R Z6772 u40 40) u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u15 Z309 15),Z4150,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1401 28),(R (R Z5026 u12 12) u76 76),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2338,Z5970,Z2338,Z2338⟩,⟨(R u63 Z3238 63),Z6966,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4502,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1783,(R Z5175 u106 106),Z1783,Z1783⟩,⟨Z2541,Z6256,Z2541,Z2541⟩,⟨Z3451,(R (R Z7153 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z767 15),Z4758,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,Z5423,Z1929,Z1929⟩,⟨(R u126 Z2787 126),(R Z6590 u116 116),(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3680,(R (R Z7617 u40 40) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4000,Z7848,(R u84 Z173 84)⟩,⟨Z1262,(R (R Z4962 u12 12) u76 76),Z1262,Z1262⟩,⟨Z2204,Z5744,Z2204,Z2204⟩,⟨(R u127 Z3061 127),Z6846,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z364,(R Z4274 u86 86),Z364,Z364⟩,⟨(R u94 Z1527 94),(R (R Z5049 u12 12) u76 76),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2363,Z6026,Z2363,Z2363⟩,⟨(R u127 Z3260 127),(R (R (R Z7018 u40 40) u104 104) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4590,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,(R Z5331 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2595 49),(R Z6334 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3500,Z7172,Z3500,Z3500⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z4799,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1973 u104 104),Z5506,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6632 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3730,(R (R Z7753 u40 40) u104 104),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3742,(R Z7759 u110 110),(R u1 Z7 1)⟩,⟨(R u84 Z948 84),Z4817,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1989,Z5527,Z1989,Z1989⟩,⟨Z2860,(R (R (R Z6640 u40 40) u104 104) u110 110),Z2860,Z2860⟩⟩,⟨⟨(R Z189 u76 76),Z4016,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1273,(R (R Z4969 u12 12) u76 76),Z1273,Z1273⟩,⟨Z2219,Z5757,Z2219,Z2219⟩,⟨Z3073,(R Z6852 u110 110),Z3073,Z3073⟩⟩,⟨⟨Z380,(R (R Z4288 u86 86) u106 106),Z380,Z380⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5078 u86 86),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R Z2373 u62 62),Z6043,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 Z3271 63),(R Z7024 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z671,Z4604,Z671,Z671⟩,⟨Z1822,(R Z5337 u86 86),Z1822,Z1822⟩,⟨(R u49 Z2610 49),Z6410,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,Z7361,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3771,(R Z7787 u110 110),(R u65 Z30 65)⟩,⟨Z1063,(R Z4869 u106 106),Z1063,Z1063⟩,⟨Z2087,Z5555,Z2087,Z2087⟩,⟨(R u49 Z2927 49),Z6672,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z247,(R (R Z4064 u12 12) u76 76),Z247,Z247⟩,⟨(R u28 (R u18 Z1303 18) 28),(R (R Z4992 u12 12) u76 76),(R u28 (R u18 Z1303 18) 28),(R u28 (R u18 Z1303 18) 28)⟩,⟨Z2245,(R Z5798 u106 106),Z2245,Z2245⟩,⟨(R (R Z3122 u92 92) u116 116),Z6872,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4386,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5120 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6084,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3319,Z7072,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),(R Z4658 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1868 u116 116),(R Z5369 u86 86),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2673 u20 20),Z6536,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3591,Z7451,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R Z7816 u116 116),(R u65 Z63 65)⟩,⟨(R u88 Z1156 88),(R (R Z4908 u12 12) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),(R Z5656 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2968,Z6735,Z2968,Z2968⟩⟩,⟨⟨Z286,(R (R Z4106 u12 12) u76 76),Z286,Z286⟩,⟨Z1381,(R (R Z5013 u12 12) u76 76),Z1381,Z1381⟩,⟨(R (R Z2290 u76 76) u106 106),Z5853,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u126 Z3208 126),Z6899,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z491,Z4470,Z491,Z491⟩,⟨Z1750,(R Z5158 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2529 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z7135,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4738 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1906,(R Z5387 u86 86),Z1906,Z1906⟩,⟨Z2753,Z6568,Z2753,Z2753⟩,⟨Z3644,(R Z7485 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R Z7833 u110 110),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z4946 u12 12) u76 76) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2151,Z5720,Z2151,Z2151⟩,⟨Z3018,Z6791,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R Z4164 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,(R (R Z5034 u12 12) u76 76),Z1447,Z1447⟩,⟨(R Z2344 u110 110),Z5996,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3249 127),(R Z6998 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨Z1791,Z5185,Z1791,Z1791⟩,⟨(R u49 Z2546 49),Z6272,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,Z7158,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z793 79),Z4766,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1934,Z5446,Z1934,Z1934⟩,⟨Z2806,(R (R Z6603 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3688,(R (R Z7734 u40 40) u104 104),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3749,(R Z7765 u110 110),(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z952 84),Z4822,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2002 u40 40),Z5534,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6644 u40 40) u104 104) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1282,(R (R Z4975 u12 12) u76 76),Z1282,Z1282⟩,⟨Z2229,(R Z5770 u106 106),Z2229,Z2229⟩,⟨Z3085,Z6857,Z3085,Z3085⟩⟩,⟨⟨(R u88 Z391 88),(R Z4302 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5088,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6062,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7030,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4622 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1832,(R Z5344 u86 86),Z1832,Z1832⟩,⟨(R u113 Z2635 113),Z6418,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R (R Z7377 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R Z7795 u116 116),Z35⟩,⟨(R Z1072 u86 86),Z4879,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2104,Z5562,Z2104,Z2104⟩,⟨Z2935,(R Z6694 u110 110),Z2935,Z2935⟩⟩,⟨⟨Z261,(R (R Z4074 u12 12) u76 76),Z261,Z261⟩,⟨(R u94 Z1321 94),(R (R Z4999 u12 12) u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2253,Z5812,Z2253,Z2253⟩,⟨(R u63 Z3137 63),Z6877,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4410,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5138,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6092 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,Z7098,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),Z4680,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1873,(R Z5374 u86 86),Z1873,Z1873⟩,⟨(R u49 Z2717 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3615,(R Z7464 u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R (R Z7821 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2139,Z5670,Z2139,Z2139⟩,⟨(R Z2988 u62 62),(R (R Z6741 u40 40) u104 104),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z295,(R (R Z4112 u12 12) u76 76),Z295,Z295⟩,⟨(R Z1388 u92 92),(R (R Z5018 u12 12) u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5890,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 (R u94 Z3216 94) 126),Z6933,(R u126 (R u94 Z3216 94) 126),(R u126 (R u94 Z3216 94) 126)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4484,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1759 u106 106),Z5163,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2533 113),(R Z6154 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7140,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,(R Z5393 u86 86),Z1913,Z1913⟩,⟨(R Z2774 u62 62),(R (R Z6575 u40 40) u104 104),(R Z2774 u62 62),(R Z2774 u62 62)⟩,⟨Z3651,(R (R Z7598 u40 40) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z139,Z3885,(R Z7838 u110 110),Z139⟩,⟨Z1235,(R (R (R Z4950 u12 12) u76 76) u86 86),Z1235,Z1235⟩,⟨Z2155,Z5728,Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6817,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4178,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1478 94),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2350,(R (R Z6004 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u127 Z3253 127),Z7004,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4538,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1799,(R Z5314 u86 86),Z1799,Z1799⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6292,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3488,(R Z7163 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4788 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1944,(R Z5466 u106 106),Z1944,Z1944⟩,⟨(R u63 Z2815 63),(R Z6618 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,Z7742,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R (R Z7769 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z1023,Z4847,Z1023,Z1023⟩,⟨Z2022,Z5538,Z2022,Z2022⟩,⟨(R u88 Z2889 88),(R (R Z6648 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,(R (R Z4981 u12 12) u76 76),Z1287,Z1287⟩,⟨Z2236,Z5779,Z2236,Z2236⟩,⟨(R u28 Z3091 28),Z6861,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z406,(R Z4344 u106 106),Z406,Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5104,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6070,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7034 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z702,Z4632,Z702,Z702⟩,⟨(R Z1843 u40 40),(R Z5352 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2653,Z6428,Z2653,Z2653⟩,⟨Z3553,(R (R Z7381 u40 40) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R u18 Z1083 18),Z4894,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2109,(R Z5569 u106 106),Z2109,Z2109⟩,⟨(R u113 Z2947 113),Z6710,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z268,(R (R Z4084 u12 12) u76 76),Z268,Z268⟩,⟨Z1341,(R (R Z5004 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2263,Z5828,Z2263,Z2263⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6883,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z465,Z4440,Z465,Z465⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5144,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z6110,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3335,(R Z7104 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z742 79),Z4700,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1893,(R Z5378 u86 86),Z1893,Z1893⟩,⟨(R u113 Z2732 113),Z6552,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R (R Z7825 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1171,(R (R (R Z4937 u12 12) u76 76) u86 86),Z1171,Z1171⟩,⟨Z2143,(R Z5691 u106 106),Z2143,Z2143⟩,⟨(R u126 Z2992 126),(R Z6745 u116 116),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R Z299 u86 86),Z4134,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1393,(R (R Z5023 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2304,Z5958,Z2304,Z2304⟩,⟨(R u63 Z3232 63),Z6941,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨(R Z1763 u106 106),(R Z5172 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2537 113),Z6162,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R (R Z7145 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4749 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1922,(R Z5413 u86 86),Z1922,Z1922⟩,⟨(R Z2778 u62 62),Z6584,(R Z2778 u62 62),(R Z2778 u62 62)⟩,⟨Z3665,(R (R (R Z7614 u40 40) u104 104) u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3978,(R Z7845 u110 110),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1256 u17 17),(R (R Z4956 u12 12) u76 76),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2197,Z5739,Z2197,Z2197⟩,⟨(R u127 Z3051 127),Z6843,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4266 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1482 94),(R (R Z5045 u12 12) u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2357,(R Z6018 u116 116),Z2357,Z2357⟩,⟨(R u127 Z3257 127),Z7011,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4568,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,(R Z5327 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2575 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,(R (R Z7167 u110 110) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z4792 u86 86) u106 106),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z1969,(R Z5489 u106 106),Z1969,Z1969⟩,⟨(R u127 Z2840 127),(R (R Z6629 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3725,(R (R (R Z7750 u40 40) u104 104) u110 110),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u65 Z26 65)⟩,⟨(R Z1044 u17 17),Z4859,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z2028 u104 104),Z5547,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2917 49),Z6656,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4058 u12 12) u76 76) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1296 18),(R (R Z4987 u12 12) u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2241,Z5786,Z2241,Z2241⟩,⟨(R Z3118 u116 116),(R (R (R Z6866 u40 40) u104 104) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4360,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5108 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2476 u40 40),(R (R Z6076 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3299 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4640,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1859,(R Z5365 u86 86),Z1859,Z1859⟩,⟨(R Z2669 u20 20),(R Z6439 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3581,(R (R Z7416 u40 40) u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3816,(R Z7805 u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1129,Z4901,Z1129,Z1129⟩,⟨Z2128,(R Z5591 u106 106),Z2128,Z2128⟩,⟨(R u113 Z2956 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z275,(R (R (R Z4096 u12 12) u76 76) u106 106),Z275,Z275⟩,⟨(R u28 Z1350 28),(R (R Z5008 u12 12) u76 76),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2274,(R Z5843 u106 106),Z2274,Z2274⟩,⟨(R u127 Z3163 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4452,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1733,(R Z5150 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2525 113),Z6134,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,Z7131,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),Z4724,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1899,(R (R Z5383 u86 86) u106 106),Z1899,Z1899⟩,⟨(R u113 Z2743 113),(R Z6558 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R Z7480 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R (R (R Z7829 u40 40) u104 104) u110 110),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z4942 u12 12) u76 76) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2147,Z5713,Z2147,Z2147⟩,⟨(R u126 Z3004 126),Z6784,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u15 Z314 15),Z4154,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u28 Z1407 28),(R (R Z5027 u12 12) u76 76),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2339,Z5978,Z2339,Z2339⟩,⟨(R u63 Z3241 63),Z6992,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4504,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1786,(R Z5176 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2542 49),Z6264,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R (R (R Z7154 u40 40) u104 104) u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z768 15),Z4760,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,Z5426,Z1930,Z1930⟩,⟨(R u126 Z2790 126),Z6596,(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3682,Z7625,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4002,(R (R Z7850 u110 110) u116 116),(R u84 Z177 84)⟩,⟨Z1264,(R (R Z4963 u12 12) u76 76),Z1264,Z1264⟩,⟨Z2212,Z5747,Z2212,Z2212⟩,⟨(R u127 Z3062 127),Z6847,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4276 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1529 94),(R (R Z5051 u12 12) u76 76),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2366,Z6030,Z2366,Z2366⟩,⟨(R u127 Z3261 127),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4592,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,(R Z5332 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2596 49),(R Z6338 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3505,(R (R Z7325 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z917,Z4803,Z917,Z917⟩,⟨(R (R Z1974 u104 104) u110 110),Z5510,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u127 Z2850 127),(R (R Z6634 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3733,Z7754,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33669 ok33669)
