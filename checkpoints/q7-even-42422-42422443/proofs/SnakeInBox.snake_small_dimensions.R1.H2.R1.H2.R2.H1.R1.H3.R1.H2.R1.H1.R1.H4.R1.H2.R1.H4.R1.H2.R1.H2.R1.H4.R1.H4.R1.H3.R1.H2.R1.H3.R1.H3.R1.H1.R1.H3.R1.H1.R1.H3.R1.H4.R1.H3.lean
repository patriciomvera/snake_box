import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 891794094777925652) (lf 57349)) (node (lf 319523) (lf 7379562399781945344016) (lf 319523) (lf 319523)) (node (lf 50032947060747) (lf 900825484228100160) (lf 50032947060747) (lf 50032947060747)) (node (lf 7986798631) (lf 107764957872188) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033271307) (lf 3162467) (lf 891802893152731172) (lf 5033271307)) (node (lf 1581201) (lf 837769590141796376) (lf 1581201) (lf 1581201)) (node (lf 647185) (lf 9150566957436944203852) (lf 647185) (lf 647185)) (node (lf 7718199347) (lf 972854491231649800) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 136352529055768) (lf 990885383489945642) (lf 5570207763)) (node (lf 1515703) (lf 8043600157037493141532) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061571270) (lf 1004384090159480844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521802424) (lf 107759119400968) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1286173) (lf 117653516222499) (lf 990910671452045372) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1116988373153251374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369885) (lf 1004423674189283364) (lf 8389369885) (lf 8389369885)) (node (lf 8657969217) (lf 7453313345080875483148) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335431) (lf 3350935) (lf 945837292588253204) (lf 1335431)) (node (lf 11745419399) (lf 7600977371862391160848) (lf 11745419399) (lf 11745419399)) (node (lf 129207314768011) (lf 981890277923520576) (lf 129207314768011) (lf 129207314768011)) (node (lf 1925227) (lf 972885277557686335) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3285391) (lf 765703200144965670) (lf 1155085)) (node (lf 12550824083) (lf 918839882200645656) (lf 12550824083) (lf 12550824083)) (node (lf 63228026183699) (lf 9298276019115222040654) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250681444) (lf 90163980304392) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944596496389) (lf 1116988376039227438) (lf 972875383026942002) (lf 15944596496389)) (node (lf 102816351084699) (lf 9298023790048298139676) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 972882532268441612) (lf 5973385241) (lf 5973385241)) (node (lf 16846250203) (lf 6272559594774731063308) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682645) (lf 819734300642705424) (lf 972885278631592004) (lf 121506840682645)) (node (lf 56630687883271) (lf 7527172402059630149686) (lf 56630687883271) (lf 56630687883271)) (node (lf 1827023) (lf 1004421475300212774) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 9002893890470824935436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 7231889378995314442276) (lf 4630683653)) (node (lf 837765199679471754) (lf 1134986279256752144) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 630853) (lf 7896134315027861192776) (lf 630853) (lf 630853)) (node (lf 925773) (lf 1004421477716131914) (lf 925773) (lf 925773))) (node (node (lf 918813498284261508) (lf 3416479) (lf 1098969576328626214) (lf 918813498284261508)) (node (lf 101167016476820) (lf 112155823800344) (lf 101167016476820) (lf 101167016476820)) (node (lf 51132995625029) (lf 9298276025712291807322) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896951) (lf 882798990016725000) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838659603) (lf 1080966176089964602) (lf 882806689014251576) (lf 5838659603)) (node (lf 68723839311901) (lf 8855364982673246896156) (lf 68723839311901) (lf 68723839311901)) (node (lf 67626206978131) (lf 122605479100436) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153060609606975708) (lf 7305649320498383061004) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319067) (lf 7526974222785304559632) (lf 9003002018643323879512) (lf 1319067)) (node (lf 8486430125394151096454) (lf 8855401025763917086774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 1004418177033715754) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 738671706776043540) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 882795691481989156) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 927827290380009496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120960037978252) (lf 9150666034429723279432) (lf 120960037978252) (lf 120960037978252)) (node (lf 8855513644349823500462) (lf 122610311299164) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 8117396148228301717546) (lf 13892706443)) (node (lf 135801968418967) (lf 138546787287064) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632900) (lf 14965768200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926621024313) (lf 909828284765110280) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1946378251) (lf 109964249694280) (lf 945863679390810172) (lf 1946378251)) (node (lf 11806492703664705568800) (lf 7084387489496965791790) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9224371956933029675162) (lf 860280998322323492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 6789167508031340363788) (lf 2056415) (lf 2056415))) (node (node (lf 2214830105) (lf 9297942718657935556624) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745221) (lf 7600977394952135344186) (lf 57730333745221) (lf 57730333745221)) (node (lf 827461) (lf 1098983324385181746) (lf 827461) (lf 827461)) (node (lf 3260709) (lf 7231889370199221420052) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548869) (lf 3506487) (lf 990873288056471572) (lf 548869)) (node (lf 1368227) (lf 7896071233846752313360) (lf 1368227) (lf 1368227)) (node (lf 58829979607051) (lf 9150485886046581620800) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577781959) (lf 118760074313788) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033385995) (lf 3309923) (lf 909817291662245924) (lf 5033385995)) (node (lf 131954281660560) (lf 927841584031383576) (lf 131954281660560) (lf 131954281660560)) (node (lf 630801) (lf 9298276018015710412876) (lf 630801) (lf 630801)) (node (lf 16443662515) (lf 738671705165299720) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 882803388063383602) (lf 12013707411)) (node (lf 16711622839) (lf 7379535384781250838556) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 1004393985764278284) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 1098987168514752520) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 131948912214051) (lf 1098999263142838332) (lf 51131384569877)) (node (lf 112713432342661) (lf 9150666020136072118318) (lf 112713432342661) (lf 112713432342661)) (node (lf 139103053766861) (lf 1098983323445657636) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050817) (lf 828739304229896204) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597579) (lf 3473729) (lf 9002983966861419020308) (lf 1597579)) (node (lf 8486322024707295297670) (lf 8855355968876922372112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 9298140903429819285568) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7181262891) (lf 1098986074036666436) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946263557) (lf 3277173) (lf 7231952430489609371686) (lf 1946263557)) (node (lf 133602945163411) (lf 1080969471201902616) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361377491) (lf 1135024762163740756) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 945846087204503560) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187346) (lf 864791194952532022) (lf 891813885987225656) (lf 10182981046451145187346)) (node (lf 1126004372998078634) (lf 8043681221830785957916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973286937) (lf 1098983321835044876) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 7305577262904345001996) (lf 2072701) (lf 2072701))) (node (node (lf 8117288054694580748428) (lf 918813493921251344) (lf 1098986069003403332) (lf 8117288054694580748428)) (node (lf 98531217821732469624815622) (lf 7600977392753112088630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 1098983323579875366) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 7969903243938975268876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 8117333094534983532580) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 8855419019271705673744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 630797) (lf 9298086864632337252424) (lf 630797) (lf 630797)) (node (lf 1957999) (lf 1098989372571549770) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3441023) (lf 7969885243834116915238) (lf 1171471)) (node (lf 134152365310100) (lf 1117004865827602456) (lf 134152365310100) (lf 134152365310100)) (node (lf 46734814781461) (lf 122604941836296) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 93465468026888) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 918839888039215168) (lf 891813888269008952) (lf 12282159239)) (node (lf 516155) (lf 1116978477548601372) (lf 516155) (lf 516155)) (node (lf 67626072694811) (lf 1004413777510744084) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056891) (lf 8117306059743079727116) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 8043483056850111528976) (lf 1826977) (lf 1826977)) (node (lf 4899528773) (lf 9298276005921082507318) (lf 4899528773) (lf 4899528773)) (node (lf 1990891) (lf 105014769811498) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 7748371182666264117268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 972867685371576356) (lf 13356032135)) (node (lf 11745452199) (lf 1080949679992307736) (lf 11745452199) (lf 11745452199)) (node (lf 5302214671) (lf 7896134317226884448332) (lf 5302214671) (lf 5302214671)) (node (lf 8657969257) (lf 134155384815720) (lf 8657969257) (lf 8657969257))) (node (node (lf 7600842263877932630150) (lf 1116982327450206224) (lf 891806189405831210) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 1080983764853276696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 122608834625544) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 1098979471933243400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107127819) (lf 1117002671837872200) (lf 1098986069003108412) (lf 6107127819)) (node (lf 1153027620231119008) (lf 864786791604420654) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6241869909) (lf 828752495617966116) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 7969759128750899150860) (lf 2023615) (lf 2023615))) (node (node (lf 2214797329) (lf 7600878292670588829712) (lf 2214797329) (lf 2214797329)) (node (lf 5973286921) (lf 9298077849736501100602) (lf 5973286921) (lf 5973286921)) (node (lf 6778560549) (lf 1004410481391730744) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 801722101559345172) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 7969876226739257507860) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 9298023783451228373008) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410416455883) (lf 7896125303430559924288) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755017) (lf 134153237332028) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3228009) (lf 9002956954059747770404) (lf 11476770955)) (node (lf 63225878437907) (lf 900822184887795736) (lf 63225878437907) (lf 63225878437907)) (node (lf 7583899665) (lf 1117005965339295822) (lf 7583899665) (lf 7583899665)) (node (lf 16846315699) (lf 882786895388639240) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 819750800632234030) (lf 990889780730888242) (lf 12013756563)) (node (lf 16711688377) (lf 9150422815860589019164) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603545) (lf 105012756185100) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255266875) (lf 1098993765584617480) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663781805736280084) (lf 1080983768276009050) (lf 9002902928456405270596) (lf 85837127663781805736280084)) (node (lf 918844288368394372) (lf 9150422830154240180278) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 138553297944780) (lf 1004400584578973734) (lf 138553297944780) (lf 138553297944780)) (node (lf 1157563659344281792) (lf 972854491232043020) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 872488965) (lf 3178821) (lf 6272640672762163413028) (lf 872488965)) (node (lf 1515685) (lf 7896134284241535614992) (lf 1515685) (lf 1515685)) (node (lf 6241755211) (lf 7600977402648716738632) (lf 6241755211) (lf 6241755211)) (node (lf 16846250155) (lf 1004418178912763974) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787531) (lf 3375481) (lf 9002839861568947552294) (lf 112709673787531)) (node (lf 16443187379) (lf 927851479636181016) (lf 16443187379) (lf 16443187379)) (node (lf 981902380672499858) (lf 1117024657037197396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 1098968476816801800) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312403) (lf 1135007172595253302) (lf 990893079265771576) (lf 10537312403)) (node (lf 4362575931) (lf 7600977378459460927516) (lf 4362575931) (lf 4362575931)) (node (lf 136354006221000) (lf 860278798225293332) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389566557) (lf 666609717644263436) (lf 8389566557) (lf 8389566557))) (node (node (lf 990879889489035404) (lf 981863889643962384) (lf 8117540281008563880010) (lf 990879889489035404)) (node (lf 127008023060679) (lf 9298077847537477845046) (lf 127008023060679) (lf 127008023060679)) (node (lf 942187) (lf 105014769451050) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 9002956940865608237068) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3211601) (lf 9002812838871671652388) (lf 1105927)) (node (lf 499755) (lf 9298239956233342550032) (lf 499755) (lf 499755)) (node (lf 121509793849541) (lf 1117002666804412488) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 1004423677276291154) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 95668450910254) (lf 972868785957175334) (lf 5301723147)) (node (lf 31339772698647) (lf 981897974504865816) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076821) (lf 122606552645640) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 945853783786012680) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346069) (lf 981890282822516800) (lf 8117540271112959230008) (lf 48929945346069)) (node (lf 1564859) (lf 9298140883638609985564) (lf 1564859) (lf 1564859)) (node (lf 121510733439179) (lf 1004423673115541524) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889000144529899582) (lf 6567788564747913576460) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1826971) (lf 6715398548333900709904) (lf 1826971) (lf 1826971)) (node (lf 7047028807) (lf 8043645209526441345082) (lf 7047028807) (lf 7047028807)) (node (lf 1990819) (lf 882810542271004722) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 9002749779680795328532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 7305793448880598712356) (lf 9739988966106397196292)) (node (lf 16040452263) (lf 837765192095219736) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998051014) (lf 963882476215369804) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181843694) (lf 765688905285599240) (lf 17181843694) (lf 17181843694))) (node (node (lf 2214731785) (lf 102265520603160) (lf 93465468174378) (lf 2214731785)) (node (lf 35737953558553) (lf 1135043453861691416) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104419557713690646) (lf 122609640030216) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775554777) (lf 115454224334856) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550643867) (lf 112155823800355) (lf 108858631045180) (lf 12550643867)) (node (lf 680003) (lf 7600977388355065577518) (lf 680003) (lf 680003)) (node (lf 51133398294557) (lf 882810541331480612) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 6789203536828359393292) (lf 2105473) (lf 2105473))) (node (node (lf 270353) (lf 9150404794865009737744) (lf 270353) (lf 270353)) (node (lf 118760746303684) (lf 1116994970223018042) (lf 118760746303684) (lf 118760746303684)) (node (lf 134155788124324) (lf 1004418177973239864) (lf 134155788124324) (lf 134155788124324)) (node (lf 3391789) (lf 7231952420594004721684) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 891794097059708948) (lf 1335429)) (node (lf 1368103) (lf 8043681215233716191248) (lf 1368103) (lf 1368103)) (node (lf 120410282221707) (lf 927847081992372288) (lf 120410282221707) (lf 120410282221707)) (node (lf 13282160193960349040712) (lf 909834889686761540) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476885643) (lf 3178861) (lf 990882084955062308) (lf 11476885643)) (node (lf 11289920815357025861650) (lf 1080966172666970136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 50033618231379) (lf 8855419053356566134862) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 1098959680723648520) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 927837191689322542) (lf 891810589734125618) (lf 1220629)) (node (lf 94902964506261946789871642) (lf 7600923335263932383260) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 48934106505241) (lf 1004411577950584844) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599003) (lf 1098999263142838280) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 1117024662070427760) (lf 8117513256112264724548) (lf 86322065875085)) (node (lf 1630279) (lf 864791189650931766) (lf 1630279) (lf 1630279)) (node (lf 1135028616763637916) (lf 1004410480183771174) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 7969741127546529169444) (lf 1409392645)) (node (lf 102816082649227) (lf 9298086833846011674640) (lf 102816082649227) (lf 102816082649227)) (node (lf 42336231399437) (lf 8855355999663247949896) (lf 42336231399437) (lf 42336231399437)) (node (lf 925803) (lf 122608834904134) (lf 925803) (lf 925803))) (node (node (lf 112710479126669) (lf 3539321) (lf 945847186716327974) (lf 112710479126669)) (node (lf 12416491669) (lf 1080973869248479256) (lf 12416491669) (lf 12416491669)) (node (lf 51133264076883) (lf 9150666042126304673878) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982863588) (lf 972868784883023880) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910035) (lf 927843788759089210) (lf 7453367412465659838520) (lf 1677910035)) (node (lf 8389107771) (lf 8855355975473992138780) (lf 8389107771) (lf 8389107771)) (node (lf 136354006221000) (lf 1004400583371014164) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245789) (lf 6567779557548658819084) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 6420169578360718196752) (lf 990907373722501202) (lf 221199)) (node (lf 118211393151111) (lf 9298086854736732602422) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925349) (lf 891817740988891178) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 990868890815528972) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 7969822192339821985828) (lf 2617368583)) (node (lf 303117) (lf 837755296490422296) (lf 303117) (lf 303117)) (node (lf 120960038027460) (lf 9298122893429356281928) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943791) (lf 1099000918718709842) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 864780748316999696) (lf 7231952432688632627242) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 117653516222488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045637) (lf 122607492284424) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 1098976173398310920) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846089) (lf 1135012670153392192) (lf 9003002001051137835064) (lf 48932092846089)) (node (lf 11806208975238779568160) (lf 6863008546213539004462) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 120410684874907) (lf 1099000914557960212) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 7748380185467472363532) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 783705505637187600) (lf 1564815) (lf 1564815)) (node (lf 57729259986953) (lf 7600959380553625829434) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 1004421476105519154) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 7748380189865518874644) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205143287027277828) (lf 3440993) (lf 8117450188125295378468) (lf 9740205143287027277828)) (node (lf 8781505959233624260750) (lf 95663149137944) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1135019264605585484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 882782497342062600) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 10939432984) (lf 882798992432857130) (lf 1204243)) (node (lf 1405158271937331224) (lf 9297942725255005323292) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804250415303) (lf 14966128648) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 134148203708424) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550627467) (lf 113255335444515) (lf 111057654333500) (lf 12550627467)) (node (lf 1728707) (lf 9150512897748741242926) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 909832139095752740) (lf 8389369941) (lf 8389369941)) (node (lf 8658034801) (lf 9002812825677532119052) (lf 8658034801) (lf 8658034801))) (node (node (lf 12953329809) (lf 8043618164838932889616) (lf 12953329809) (lf 12953329809)) (node (lf 14497161414) (lf 9298239979323086733370) (lf 14497161414) (lf 14497161414)) (node (lf 7047274567) (lf 105015709335608) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 8117396136133673811988) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3326259) (lf 909808493555843092) (lf 90117)) (node (lf 352291) (lf 7527136352371890192400) (lf 352291) (lf 352291)) (node (lf 58829979639883) (lf 7896107289032050409536) (lf 58829979639883) (lf 58829979639883)) (node (lf 6912794663) (lf 122608834625596) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3195235) (lf 9002902910864219226148) (lf 2885804043)) (node (lf 1974465) (lf 864791188308672536) (lf 1974465) (lf 1974465)) (node (lf 7583948817) (lf 9298140910026889052236) (lf 7583948817) (lf 7583948817)) (node (lf 16577896691) (lf 990868890009567240) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 138549404860440) (lf 828760191998033970) (lf 5570453523)) (node (lf 16711622839) (lf 8855256896282189807644) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 860277698176778252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 1098986069003108360) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 18143888187405) (lf 117660831105108) (lf 118754235842620) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 1135002771931168814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68725718556749) (lf 90166933315620) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056833) (lf 7748461250260765179916) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1597575) (lf 3375425) (lf 9002956945263654748180) (lf 1597575)) (node (lf 15503581351) (lf 918813494458548240) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478226456770) (lf 1080969471202066496) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 876619) (lf 1004421477313478724) (lf 876619) (lf 876619))) (node (node (lf 1140957189) (lf 3482023) (lf 7969759143044550311974) (lf 1140957189)) (node (lf 16308986035) (lf 927847081589604376) (lf 16308986035) (lf 16308986035)) (node (lf 102158438020456222141603906) (lf 981902372551442516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681428) (lf 882795691481792520) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 46731190542357) (lf 1135002774548742190) (lf 9003001997752602951730) (lf 46731190542357)) (node (lf 138001260109995) (lf 7527172387765978988572) (lf 138001260109995) (lf 138001260109995)) (node (lf 48933972287513) (lf 1004421473555382284) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846250171) (lf 6567707499954620760076) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 837748699420622864) (lf 9002983993249698086980) (lf 121506840682637)) (node (lf 98531217821735768226848834) (lf 7600959378354602573878) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 761945) (lf 1004423674323501094) (lf 761945) (lf 761945)) (node (lf 3318163) (lf 7969885229540465754124) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 7305676355290286866468) (lf 4630814725)) (node (lf 1053944579064422562) (lf 8043744265628499492880) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5167947789) (lf 8043708267617806041160) (lf 5167947789) (lf 5167947789)) (node (lf 1024101) (lf 1004423676739420234) (lf 1024101) (lf 1024101))) (node (node (lf 918820095555379338) (lf 3539325) (lf 7748515307749944885286) (lf 918820095555379338)) (node (lf 134152768077988) (lf 963882476215304216) (lf 134152768077988) (lf 134152768077988)) (node (lf 64327672045651) (lf 9298276037806919712880) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 891806189405683720) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 1116994973108994106) (lf 9002893914660080746552) (lf 5838921751)) (node (lf 8389107741) (lf 9298086840443081441308) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278171) (lf 882810540257738772) (lf 51133398278171) (lf 51133398278171)) (node (lf 140754468946140) (lf 7453223273088327909388) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1319063) (lf 7600761199080276983824) (lf 1098997064119681112) (lf 1319063)) (node (lf 8486466154191170060422) (lf 8855419040162426601526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 972882534281707562) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 7231862348601457147924) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 891802890870947876) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 85767544340504) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1695823) (lf 9298239987019668127816) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1098999268176199772) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 981874338628845584) (lf 828755796904312874) (lf 11745222791)) (node (lf 135801968320663) (lf 1080981565829988376) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762089264516544363790356) (lf 107764957872136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66527500640313) (lf 972878680487821320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959660571) (lf 963880284506996808) (lf 972885277557686332) (lf 3959660571)) (node (lf 12953526433) (lf 837765193840148526) (lf 12953526433) (lf 12953526433)) (node (lf 9224371956933029609626) (lf 1004396186398179364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 765688906493804556) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 6863008529720864587792) (lf 2214830097) (lf 2214830097)) (node (lf 48933166948361) (lf 918836584202731578) (lf 48933166948361) (lf 48933166948361)) (node (lf 827429) (lf 105015708975160) (lf 827429) (lf 827429)) (node (lf 3309861) (lf 7969759133148945661972) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3522871) (lf 81370840268820) (lf 90119)) (node (lf 1400995) (lf 8043645186436697161744) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 9298059838636526469184) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781927) (lf 122610311200828) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3342691) (lf 7969939285930133831716) (lf 5033517067)) (node (lf 1466419) (lf 1080963973643681816) (lf 1466419) (lf 1466419)) (node (lf 7583932433) (lf 963883575726997582) (lf 7583932433) (lf 7583932433)) (node (lf 16577880275) (lf 765693303332175880) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 981874339434151964) (lf 891810587452342322) (lf 14161191059)) (node (lf 1581241) (lf 7527109337371195686940) (lf 1581241) (lf 1581241)) (node (lf 5973401685) (lf 1004396184787566604) (lf 5973401685) (lf 5973401685)) (node (lf 8389615675) (lf 972888576092618760) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 136347495596067) (lf 134148204068924) (lf 51131384569869)) (node (lf 125907571875973) (lf 9298239972726016966702) (lf 125907571875973) (lf 125907571875973)) (node (lf 121510733389981) (lf 1099000915631702052) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249018097) (lf 9002839847275296391180) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3506497) (lf 990873288862040084) (lf 1335443)) (node (lf 1368229) (lf 9150503874056812068880) (lf 1368229) (lf 1368229)) (node (lf 8634058124478159274122) (lf 9150666030031676768320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1099000917779185732) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620109) (lf 3309941) (lf 7969822193439333613606) (lf 5167620109)) (node (lf 8929061901273685835922) (lf 1116998268757737496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410953375891) (lf 1080983764853276756) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 972867685371379720) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981044251920580612) (lf 900827140072210486) (lf 909828284765143096) (lf 10182981044251920580612)) (node (lf 1126004372998078618) (lf 8855337961075482624028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901657) (lf 1099000914021089292) (lf 8120901657) (lf 8120901657)) (node (lf 8389615709) (lf 7453151215494289850380) (lf 8389615709) (lf 8389615709))) (node (node (lf 990879889489084564) (lf 927820693310210064) (lf 7969903275824812474438) (lf 990879889489084564)) (node (lf 118211393167559) (lf 918834385179476022) (lf 118211393167559) (lf 118211393167559)) (node (lf 942181) (lf 1099000915765919782) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 8117477196528920117260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 765702103586127908) (lf 11074183301)) (node (lf 4093992997) (lf 9150566924451595370512) (lf 4093992997) (lf 4093992997)) (node (lf 6241755205) (lf 963880277192114248) (lf 6241755205) (lf 6241755205)) (node (lf 7584210991) (lf 1099000918181838922) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3506559) (lf 7969903258232626429990) (lf 3154255887)) (node (lf 134152767963284) (lf 1135019264605519896) (lf 134152767963284) (lf 134152767963284)) (node (lf 64327135158293) (lf 105013292728328) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 97860561813512) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 927847087293972544) (lf 7969903268128231079992) (lf 14429642887)) (node (lf 516151) (lf 1134992876326518812) (lf 516151) (lf 516151)) (node (lf 12765561280206010400794) (lf 945860935041040404) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1056887) (lf 738667311682322444) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 8855139796094808195088) (lf 1269911) (lf 1269911)) (node (lf 57729259987013) (lf 7379562422871689527354) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 122606955855914) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 7969732111551181389844) (lf 3490077) (lf 3490077)))) (node (node (node (lf 891803995751956615) (lf 3391835) (lf 990882084149493796) (lf 891803995751956615)) (node (lf 11745452175) (lf 1116978477548142616) (lf 11745452175) (lf 11745452175)) (node (lf 7449731143) (lf 8855365009061525962828) (lf 7449731143) (lf 7449731143)) (node (lf 925801) (lf 666609712007053320) (lf 925801) (lf 925801))) (node (node (lf 1187857) (lf 1116999919636250640) (lf 945849385739583530) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1135026961187029016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 111063492804616) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643491687329514818043960) (lf 107756703416328) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107389979) (lf 1135017068199903304) (lf 909835981346619452) (lf 6107389979)) (node (lf 565315) (lf 7527172397661583638574) (lf 565315) (lf 565315)) (node (lf 6241869901) (lf 1004403882979688484) (lf 6241869901) (lf 6241869901)) (node (lf 1958111) (lf 8117333081340843999244) (lf 1958111) (lf 1958111))) (node (node (lf 4362346521) (lf 819734302656217104) (lf 4362346521) (lf 4362346521)) (node (lf 7047028745) (lf 9150512904345811009594) (lf 7047028745) (lf 7047028745)) (node (lf 16443547845) (lf 1004411580903374904) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 7969795161945964691476) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3326265) (lf 8117450179329202356244) (lf 1106053)) (node (lf 1351813) (lf 7527172381168909221904) (lf 1351813) (lf 1351813)) (node (lf 129206509478091) (lf 8855355995265201438784) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642313) (lf 134155384815676) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3260777) (lf 8117540260117842952228) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 918836583665713176) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 925713) (lf 1135020364117213262) (lf 925713) (lf 925713)) (node (lf 16309182643) (lf 945837291111350280) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 837765199141748782) (lf 97863514685490) (lf 14161240211)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 122604942229516) (lf 5973401673) (lf 5973401673)) (node (lf 8255135803) (lf 990910671452045320) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 1135026963804553306) (lf 8117477227315245695044) (lf 85837127663781805736280076)) (node (lf 8412634141899923931268) (lf 7379562420672666271798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 121510666272924) (lf 860288695038050342) (lf 121510666272924) (lf 121510666272924)) (node (lf 3162371) (lf 990868890009960460) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 747687702123823140) (lf 1409359877)) (node (lf 12349391012) (lf 8043708236831480463376) (lf 12349391012) (lf 12349391012)) (node (lf 630859) (lf 918844280784126024) (lf 630859) (lf 630859)) (node (lf 15772246187) (lf 1004421477447696454) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093899) (lf 3424633) (lf 882796790993616934) (lf 112710479093899)) (node (lf 12013838485) (lf 109956800512024) (lf 12013838485) (lf 12013838485)) (node (lf 1089988771729391762) (lf 1135039055815114836) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980582645) (lf 765703198936973320) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312389) (lf 864793393975787578) (lf 101162049568824) (lf 10537312389)) (node (lf 35738222026781) (lf 918820091528314908) (lf 35738222026781) (lf 35738222026781)) (node (lf 14564376776) (lf 1004393986301149204) (lf 14564376776) (lf 14564376776)) (node (lf 8389566525) (lf 9002677717688710758412) (lf 8389566525) (lf 8389566525))) (node (node (lf 270363) (lf 1080943082922508304) (lf 972888577166475338) (lf 270363)) (node (lf 118210990497927) (lf 927841584434233398) (lf 118210990497927) (lf 118210990497927)) (node (lf 876579) (lf 122606955495466) (lf 876579) (lf 876579)) (node (lf 3326217) (lf 8117540246923703418892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3244369) (lf 828752495416639524) (lf 1543577607)) (node (lf 352269) (lf 9298275985030361579536) (lf 352269) (lf 352269)) (node (lf 112713566560397) (lf 1135017065582329928) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194319) (lf 115461539561554) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239495) (lf 102265520676922) (lf 801734196187250730) (lf 3154239495)) (node (lf 30239992635415) (lf 1080977167783411736) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 105014500835336) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 972875381952888840) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 1080969474624847936) (lf 972878681561825336) (lf 31337759285257)) (node (lf 1564855) (lf 9150666010240467468316) (lf 1564855) (lf 1564855)) (node (lf 138003542139083) (lf 105013293416468) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 6789149493632830849036) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 6862972500923845558288) (lf 1237135) (lf 1237135)) (node (lf 4899528713) (lf 8855301948771138011194) (lf 4899528713) (lf 4899528713)) (node (lf 8929278100447367282850) (lf 1004411580500721714) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 6789149498030877360148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 7453367401470543560740) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 864786790262095896) (lf 96218744414351) (lf 96218744414351)) (node (lf 999912930287337614) (lf 981896874993287244) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 801717702841434120) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 105564055535640) (lf 1098971775351881770) (lf 9731956877)) (node (lf 66524816023607) (lf 7379481341585722294300) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104419007622332438) (lf 122610042732552) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775554745) (lf 118753161871368) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698127515) (lf 112161125466188) (lf 1098987168514752572) (lf 14698127515)) (node (lf 1614019) (lf 918829987132964910) (lf 1614019) (lf 1614019)) (node (lf 51133398229021) (lf 1004410480049553444) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067577) (lf 801717703512834060) (lf 8658067577) (lf 8658067577))) (node (node (lf 532513) (lf 9297978747454954586128) (lf 532513) (lf 532513)) (node (lf 118760746303684) (lf 9150566947541339553850) (lf 118760746303684) (lf 118760746303684)) (node (lf 1892455) (lf 972882535221231672) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 7305739396888977145876) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 9002920916466635718676) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8855337954478412857360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 8855365002464456196160) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196222757368004680) (lf 1004413780731969604) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624369291) (lf 3195245) (lf 9003001990056021557284) (lf 13624369291)) (node (lf 12550856883) (lf 1116994970222805016) (lf 12550856883) (lf 12550856883)) (node (lf 63227757764691) (lf 9298140911126400680014) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329415253) (lf 747687700647411720) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15944596496403) (lf 95668451049518) (lf 9002902918560800620594) (lf 15944596496403)) (node (lf 94905178124558541550665770) (lf 864776895999770652) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882073) (lf 1004413776973873164) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 134148204068872) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230805) (lf 1135039058432458864) (lf 945863680867319876) (lf 121506572230805)) (node (lf 47833655336967) (lf 7896071254737473241142) (lf 47833655336967) (lf 47833655336967)) (node (lf 138553297830044) (lf 1004411579695415334) (lf 138553297830044) (lf 138553297830044)) (node (lf 3227907) (lf 7969876222341210996748) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 747687705076613156) (lf 2483134469)) (node (lf 129205167055019) (lf 981863889644453904) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241755211) (lf 9150503904843137646664) (lf 6241755211) (lf 6241755211)) (node (lf 1024107) (lf 1099000917913403462) (lf 1024107) (lf 1024107))) (node (node (lf 112710479093893) (lf 3187075) (lf 972868784883204134) (lf 112710479093893)) (node (lf 16443187365) (lf 1117002666804314136) (lf 16443187365) (lf 16443187365)) (node (lf 48933972369477) (lf 9298239994716249522262) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 801734195516096520) (lf 2023543) (lf 2023543))) (node (node (lf 1677910023) (lf 102265520816186) (lf 7748515317645549535288) (lf 1677910023)) (node (lf 68723570860061) (lf 9150503880653881835548) (lf 68723570860061) (lf 68723570860061)) (node (lf 16644776136) (lf 860288693830090772) (lf 16644776136) (lf 16644776136)) (node (lf 141304224719069) (lf 6789140486433576091660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 516123) (lf 6715317483540607893520) (lf 9003002015344788996178) (lf 516123)) (node (lf 127007486173319) (lf 981884780365381686) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990885) (lf 1004411579963850794) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 1098955282677825548) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3293523) (lf 8117396144929766834212) (lf 4764852231)) (node (lf 499725) (lf 864776894657298456) (lf 499725) (lf 499725)) (node (lf 990904631520952460) (lf 8855419050058031251528) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 1004423677678944344) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 878307490117713936) (lf 7305739408983605051434) (lf 9731956871)) (node (lf 101717107957911) (lf 119852807913496) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995510293) (lf 105015708942344) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077785) (lf 101159096745992) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210772) (lf 918844286085726280) (lf 1098979471933636664) (lf 84628054252200188107210772)) (node (lf 11806492703664705601592) (lf 7084369475098456277038) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138003407790235) (lf 747687702325149732) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 7969741114352389636108) (lf 2105535) (lf 2105535))) (node (node (lf 1826959) (lf 8043564121643404345360) (lf 1826959) (lf 1826959)) (node (lf 5973286981) (lf 8855337977568157040698) (lf 5973286981) (lf 5973286981)) (node (lf 7047258181) (lf 1004423675128807474) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 9002758786880050085908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3490145) (lf 882795693897973796) (lf 1138699)) (node (lf 1581231) (lf 1080959575597105176) (lf 1581231) (lf 1581231)) (node (lf 647245) (lf 8855401037858544992332) (lf 647245) (lf 647245)) (node (lf 7986896947) (lf 891789696731021320) (lf 7986896947) (lf 7986896947))) (node (node (lf 1543675923) (lf 13086916632) (lf 891806191687614506) (lf 1543675923)) (node (lf 1405189058262908952) (lf 7084369465202851627036) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 119311441649815) (lf 134153237331976) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284696) (lf 891820483057057800) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698111115) (lf 113260637093966) (lf 990907372917112892) (lf 14698111115)) (node (lf 1613893) (lf 963865983540953134) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 1004413778584485924) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 828739301277106188) (lf 1056889) (lf 1056889))) (node (node (lf 105563922071696) (lf 8855274904083629555728) (lf 105563922071696) (lf 105563922071696)) (node (lf 14497161412) (lf 9298276008120105762874) (lf 14497161412) (lf 14497161412)) (node (lf 7047274535) (lf 122607895380024) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 828743702276407316) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 945837291111677972) (lf 155653)) (node (lf 417827) (lf 7600923328666862616592) (lf 417827) (lf 417827)) (node (lf 50033081278475) (lf 8043681241621995257920) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911047) (lf 122609103093820) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033287691) (lf 3228003) (lf 7969903257133114802212) (lf 5033287691)) (node (lf 1974417) (lf 900819985864507416) (lf 1974417) (lf 1974417)) (node (lf 630857) (lf 9150666036628746534988) (lf 630857) (lf 630857)) (node (lf 16846332147) (lf 76972793364488) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 7969822200036403380274) (lf 10134659219)) (node (lf 12953526455) (lf 9150404801462079504412) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 1004392886252634124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410180837560) (lf 972886377069330440) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 33537050976269) (lf 119852807913507) (lf 1098997064119550012) (lf 33537050976269)) (node (lf 97926681115943859833552900) (lf 8855401021365870575662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 51132995575837) (lf 105014367158308) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050873) (lf 7969822179145682452492) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204363) (lf 3408193) (lf 8117540251321749930004) (lf 1204363)) (node (lf 12282290311) (lf 7896125277042280857616) (lf 12282290311) (lf 12282290311)) (node (lf 8043708269824413548682) (lf 1116998268757901376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 876587) (lf 107764958167108) (lf 876587) (lf 876587))) (node (node (lf 1946296333) (lf 3178869) (lf 9002812839971183280166) (lf 1946296333)) (node (lf 102816619585683) (lf 105558753935384) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438002440724053245970) (lf 1080981565829988436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724918087124272316500) (lf 891802890870751240) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 46730922074117) (lf 837769597188259894) (lf 1098976173398753330) (lf 46730922074117)) (node (lf 138001260044443) (lf 7600959364060951412764) (lf 138001260044443) (lf 138001260044443)) (node (lf 66526426865689) (lf 1004423672578670604) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846119099) (lf 6789068428839538032652) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 864770297587499024) (lf 990899677141106756) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 8855337975369133785142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1056861) (lf 105014501376038) (lf 1056861) (lf 1056861)) (node (lf 3326211) (lf 891789699013197836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 7453250307880231714852) (lf 10000375941)) (node (lf 1053937981793255562) (lf 8855401004873196158992) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 761933) (lf 8855365006862502707272) (lf 761933) (lf 761933)) (node (lf 1024077) (lf 111063493050442) (lf 1024077) (lf 1024077))) (node (node (lf 918820095354028164) (lf 3359103) (lf 7969876236634862157862) (lf 918820095354028164)) (node (lf 134152768077972) (lf 981896874993221656) (lf 134152768077972) (lf 134152768077972)) (node (lf 51132995624981) (lf 14966128703) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 909820588183601160) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 1135009371618508858) (lf 7969885253729721565240) (lf 12282159251)) (node (lf 1564735) (lf 981870486714220572) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 1004410478975811604) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105000128732) (lf 7748371178268217606156) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1319055) (lf 702640712344371216) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 9150666024534118629430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892547) (lf 1004421475568648234) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 7305649324896429572116) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 909817289648865316) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 963856087935844376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302214727) (lf 9298276015816687157320) (lf 5302214727) (lf 5302214727)) (node (lf 925807) (lf 1099000919389798492) (lf 925807) (lf 925807))) (node (node (lf 13892706439) (lf 981891930814890000) (lf 9002839863767970807850) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 1117010363385823256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400518164) (lf 122608700391432) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950943320) (lf 990893079265738760) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107144219) (lf 981894680869027912) (lf 990899676335603772) (lf 6107144219)) (node (lf 17248559289) (lf 8855274920576303972398) (lf 17248559289) (lf 17248559289)) (node (lf 9224371956382669815962) (lf 860285396368900132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 7231889365801174908940) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 7084369458605781860368) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 8855355991966666555450) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 122607895019576) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 8117333085738890510356) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3178809) (lf 1098959680723976212) (lf 155655)) (node (lf 1466531) (lf 8855301925681393827856) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 7600977398250670227520) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 12818645052) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3178857) (lf 8117513238520078680100) (lf 9597722763)) (node (lf 32439284424723) (lf 1135007169977434136) (lf 32439284424723) (lf 32439284424723)) (node (lf 925769) (lf 981897974504915022) (lf 925769) (lf 925769)) (node (lf 16577880243) (lf 828743699054886920) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 945853783786094642) (lf 12013723795)) (node (lf 16711688377) (lf 7600896313666168111132) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603593) (lf 1004400582834143244) (lf 48934106603593) (lf 48934106603593)) (node (lf 8255332411) (lf 111057654333448) (lf 8255332411) (lf 8255332411))) (node (node (lf 85835946946058649289785356) (lf 136352529055828) (lf 7969885260326791331908) (lf 85835946946058649289785356)) (node (lf 125907840311429) (lf 7084387493895012302902) (lf 125907840311429) (lf 125907840311429)) (node (lf 139103053766813) (lf 860280998456541222) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018049) (lf 882782497342455820) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 9003001981259928535060) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 9298077826646756917264) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 9298239982621621616704) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 909835989198389318) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000833945388945089052676) (lf 3342709) (lf 8117396146029278461990) (lf 81000833945388945089052676)) (node (lf 12416606373) (lf 1135012667535654936) (lf 12416606373) (lf 12416606373)) (node (lf 133605092909203) (lf 1117012562409111636) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114419) (lf 990882084149297160) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046450943836164) (lf 963870386754863158) (lf 945857082320977976) (lf 10182981046450943836164)) (node (lf 1126004372998013082) (lf 9150485866255372320796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526426767385) (lf 860277698713649172) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389615677) (lf 7969660049559096819724) (lf 8389615677) (lf 8389615677))) (node (node (lf 990879889489084556) (lf 79170474541072) (lf 972886378143219782) (lf 990879889489084556)) (node (lf 127007486189767) (lf 8855355989767643299894) (lf 127007486189767) (lf 127007486189767)) (node (lf 876647) (lf 860285396771553322) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 909804097522712588) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 9002776810074652622884) (lf 13221666949)) (node (lf 2885984269) (lf 9298140877041540218896) (lf 2885984269) (lf 2885984269)) (node (lf 5167947789) (lf 981894675970031688) (lf 5167947789) (lf 5167947789)) (node (lf 7449731119) (lf 1004421478253002834) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3539327) (lf 909818391173873702) (lf 5301739535)) (node (lf 1499191) (lf 113255335444504) (lf 1499191) (lf 1499191)) (node (lf 51133264076869) (lf 122605478772744) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 891810587452260360) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 927848738507571264) (lf 8117477220718175928376) (lf 14429905047)) (node (lf 516143) (lf 8855401011470265925660) (lf 516143) (lf 516143)) (node (lf 12765696388745191374874) (lf 1004418175557320724) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007735) (lf 9002749775282748817420) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 9150287701274697891856) (lf 1269903) (lf 1269903)) (node (lf 40136939708425) (lf 7527136375461634375738) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1098983323848310826) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 8117306064141126238228) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271623) (lf 3440987) (lf 90166933291044) (lf 13745036271623)) (node (lf 16040452267) (lf 1134992876326060056) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717255) (lf 9150512914241415659596) (lf 131405532717255) (lf 131405532717255)) (node (lf 1056881) (lf 738667307118723080) (lf 1056881) (lf 1056881))) (node (node (lf 1140973577) (lf 95668450738200) (lf 972870983906459690) (lf 1140973577)) (node (lf 9076653868811560468630) (lf 1117024657037197336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617969311018801217558) (lf 122609103093768) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 113643749955258445145505848) (lf 108856349261832) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361555) (lf 1135017070347386952) (lf 972886377069330492) (lf 10537361555)) (node (lf 581699) (lf 900815588623450158) (lf 581699) (lf 581699)) (node (lf 8389369947) (lf 105014366797860) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 765688909446594572) (lf 1958079) (lf 1958079))) (node (node (lf 270361) (lf 8043600150440423374864) (lf 270361) (lf 270361)) (node (lf 57730333745161) (lf 9298086856935755857978) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 1004413779926663224) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 9002812830075578630164) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 882786897804951572) (lf 1138821)) (node (lf 1876133) (lf 7600959357463881646096) (lf 1876133) (lf 1876133)) (node (lf 113813212455051) (lf 9150503900445091135552) (lf 113813212455051) (lf 113813212455051)) (node (lf 108807751488355205487820872) (lf 891820491177246788) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476787339) (lf 3309929) (lf 972867686445547556) (lf 11476787339)) (node (lf 11289920815357227327522) (lf 927843783054671896) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12396716463577138528272) (lf 8043744299713359953998) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 9224480056519836713138) (lf 990873288056143880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 864786796906020910) (lf 1098976173398392882) (lf 14161436819)) (node (lf 33539064487979) (lf 7379562406379015110684) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901719) (lf 882810539720867852) (lf 8120901719) (lf 8120901719)) (node (lf 16980599027) (lf 118754235842568) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663780156267462668) (lf 1117024657037197347) (lf 909834883848290372) (lf 85837127663780156267462668)) (node (lf 1026930679425286276) (lf 7527136373262611120182) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 138553297944732) (lf 1004403883113906214) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 76972793757708) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 7231871364596804927524) (lf 2483101701)) (node (lf 1400875) (lf 8855364976076177129488) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 7896125307828606435400) (lf 5167996941) (lf 5167996941)) (node (lf 1126030764498567338) (lf 1004423676470984774) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 86321394720901) (lf 3449251) (lf 891803990382575654) (lf 86321394720901)) (node (lf 16443138213) (lf 963880277192015896) (lf 16443138213) (lf 16443138213)) (node (lf 1089990970752647314) (lf 1135043453861691476) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114405) (lf 828753594659684360) (lf 16712114405) (lf 16712114405))) (node (node (lf 85771907383428) (lf 900822190994817082) (lf 1098979471933276216) (lf 85771907383428)) (node (lf 68723839311931) (lf 7896125283639350624284) (lf 68723839311931) (lf 68723839311931)) (node (lf 16644776150) (lf 860280997248581652) (lf 16644776150) (lf 16644776150)) (node (lf 8389369917) (lf 6125057699778824273932) (lf 8389369917) (lf 8389369917))) (node (node (lf 270351) (lf 1116971880478343184) (lf 8117540285406610391122) (lf 270351)) (node (lf 127007083520135) (lf 8855364996966898057270) (lf 127007083520135) (lf 127007083520135)) (node (lf 106994141370981130044981282) (lf 882810541734133802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 972854492306014220) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 7231952429390097743908) (lf 2617319431)) (node (lf 4093943821) (lf 783712100156669976) (lf 4093943821) (lf 4093943821)) (node (lf 121509793849485) (lf 8855401035659521736776) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194287) (lf 122609640210514) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 783715955024183312) (lf 9002812842170206535722) (lf 5301723143)) (node (lf 65424633258023) (lf 1117005965339246616) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 122606686879752) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 990889780730806280) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 1080971125838446656) (lf 9002983986652628320312) (lf 48929945329673)) (node (lf 1564847) (lf 9298239962830412316700) (lf 1564847) (lf 1564847)) (node (lf 121510733373595) (lf 122605479460884) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 747674507984289804) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 7527055287578597376016) (lf 1564823) (lf 1564823)) (node (lf 57730333745223) (lf 9150449853951027707962) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 1004413779524010034) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 747678906030800916) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 7748515306650433257508) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 900815587817930776) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998050958) (lf 1080976068271833164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 828739301008310280) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 109964249595928) (lf 7969876238833885413418) (lf 10805715085)) (node (lf 66524279136281) (lf 783712102706954268) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441748167) (lf 122610311200776) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283609) (lf 120952453562376) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627475) (lf 1080976071694614604) (lf 972888576092618812) (lf 12550627475)) (node (lf 1630403) (lf 9150503890549486485550) (lf 1630403) (lf 1630403)) (node (lf 68725718605853) (lf 891817740586237988) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056893) (lf 7305712370893166362636) (lf 1056893) (lf 1056893))) (node (node (lf 10805813393) (lf 7084387473004291375120) (lf 10805813393) (lf 10805813393)) (node (lf 13490503876) (lf 9298140900131284402234) (lf 13490503876) (lf 13490503876)) (node (lf 7449944167) (lf 1004421476508172344) (lf 7449944167) (lf 7449944167)) (node (lf 3359023) (lf 7453313349478921994260) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 7969939277134040809492) (lf 1138823)) (node (lf 10847144912192639614982) (lf 9150485859658302554128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416439435) (lf 9150512907644345892928) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196226605860044872) (lf 945863686705791044) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13624500363) (lf 3244397) (lf 1098968476817358884) (lf 13624500363)) (node (lf 12282388627) (lf 1135009369000722456) (lf 12282388627) (lf 12282388627)) (node (lf 47834460741651) (lf 9150666037728258162766) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867093) (lf 765702099425329160) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46730922074131) (lf 981880387217866798) (lf 9002920932959310135346) (lf 46730922074131)) (node (lf 94905178124558541550665754) (lf 8855301932278463594524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 945860934504169484) (lf 5973385289) (lf 5973385289)) (node (lf 16846315739) (lf 6051198665889813790732) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 1135043456478969976) (lf 9002956971651933814852) (lf 121506572230797)) (node (lf 56630687948871) (lf 8855301946572114755638) (lf 56630687948871) (lf 56630687948871)) (node (lf 1827035) (lf 1004413778718703654) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 8117450174931155845132) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 6789167521225479897124) (lf 4630618117)) (node (lf 129204361715851) (lf 1080943082922999824) (lf 129204361715851) (lf 129204361715851)) (node (lf 5167996941) (lf 9298077857433082495048) (lf 5167996941) (lf 5167996941)) (node (lf 925797) (lf 945866985240674378) (lf 925797) (lf 925797))) (node (node (lf 702640716170477700) (lf 3219847) (lf 990883183661121574) (lf 702640716170477700)) (node (lf 16443187349) (lf 1135017065582231576) (lf 16443187349) (lf 16443187349)) (node (lf 64327403610195) (lf 9150666044325327929434) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 828755793682972680) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 963872585778118714) (lf 7969876246530466807864) (lf 3691192343)) (node (lf 4362575901) (lf 9298077833243826683932) (lf 4362575901) (lf 4362575901)) (node (lf 1794139) (lf 1004403881905946644) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 738667308729532428) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 188431) (lf 7084252365015470014480) (lf 1098993765584797778) (lf 188431)) (node (lf 8486466157489772093634) (lf 1080963973643927606) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876163) (lf 909832139498405930) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 6272631656766815633428) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764917767) (lf 3342675) (lf 828752498369429540) (lf 4764917767)) (node (lf 1351112876378849292) (lf 900805692213133336) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 112713499443340) (lf 9150566955237920948296) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040911023) (lf 122610042863704) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 900827137522073616) (lf 7453313361573549899818) (lf 13892722831)) (node (lf 100617327796375) (lf 131948912214040) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045589) (lf 122607894986760) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 882806686598234120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107210760) (lf 927851487487967304) (lf 891820483057057852) (lf 84628054252200188107210760)) (node (lf 96718788228421268288241696) (lf 819750795330633774) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224371956933029675210) (lf 860278799299035172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 747674510937079820) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 8855220860888101011472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047028805) (lf 9150485882748046737466) (lf 7047028805) (lf 7047028805)) (node (lf 7047258149) (lf 105015306682418) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 6789167512429386874900) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812045835) (lf 3514795) (lf 9002893903664964468772) (lf 1812045835)) (node (lf 1433745) (lf 1116988373152940056) (lf 1433745) (lf 1433745)) (node (lf 647241) (lf 9150548943038434689100) (lf 647241) (lf 647241)) (node (lf 8255332435) (lf 909804095508938760) (lf 8255332435) (lf 8255332435))) (node (node (lf 1812111379) (lf 117658683621400) (lf 7969903260431649685546) (lf 1812111379)) (node (lf 1405189058732695576) (lf 7527091322972686172188) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 135804116164807) (lf 134155384815624) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284664) (lf 945863679390810120) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698373275) (lf 1080977167783411747) (lf 115455700910140) (lf 14698373275)) (node (lf 97926681115943860034904130) (lf 981880382318870574) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8389369933) (lf 1004418176631062564) (lf 8389369933) (lf 8389369933)) (node (lf 8658034753) (lf 7231952416195958210572) (lf 8658034753) (lf 8658034753))) (node (node (lf 1335331) (lf 9150422809263519252496) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1098983324787834936) (lf 7449927751) (lf 7449927751)) (node (lf 3195187) (lf 9002839851673342902292) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 972858889278554132) (lf 286725)) (node (lf 1351843) (lf 864770298930003984) (lf 1351843) (lf 1351843)) (node (lf 58829174300683) (lf 8855337980866691924032) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911015) (lf 115461539381308) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885902347) (lf 3260771) (lf 8117477209723059650596) (lf 2885902347)) (node (lf 16174817425) (lf 918834384642424856) (lf 16174817425) (lf 16174817425)) (node (lf 925773) (lf 9298239989218691383372) (lf 925773) (lf 925773)) (node (lf 16443662547) (lf 1098955282677071880) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 837759151358033948) (lf 9002839868166017318962) (lf 10403094675)) (node (lf 136902151184567) (lf 7084387479601361141788) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 860278797688422412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 108858631045128) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 119857706909780) (lf 120953259130940) (lf 51129237020685)) (node (lf 125907840344261) (lf 9298122879135705120814) (lf 125907840344261) (lf 125907840344261)) (node (lf 68725718556701) (lf 122606553202724) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 8117396131735627300876) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3440961) (lf 972858890352525332) (lf 1335435)) (node (lf 15503646887) (lf 8043699229632225706000) (lf 15503646887) (lf 15503646887)) (node (lf 8634004080183119200394) (lf 1135012667535818816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 122608700686404) (lf 7449960491) (lf 7449960491))) (node (node (lf 5167521805) (lf 3195253) (lf 828753594928267302) (lf 5167521805)) (node (lf 133603213631667) (lf 963875879145439256) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020455122562727954) (lf 1117010363385823316) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781798484) (lf 909817289648668680) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182728842672787832836) (lf 837769590745808950) (lf 882806686598266936) (lf 10182728842672787832836)) (node (lf 855786745484361882) (lf 900805693018800156) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901705) (lf 122604942589964) (lf 8120901705) (lf 8120901705)) (node (lf 9298289549712696230074) (lf 666609714691473420) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 720662262378037388) (lf 900799095143333904) (lf 9003002007648207601732) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 9150485880549023481910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585337443753328672) (lf 122606687420454) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3350935) (lf 9002902897670079692812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 7969759141945038684196) (lf 11074117765)) (node (lf 1053944578863022218) (lf 9150548910053085855760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241755149) (lf 9150512912042392404040) (lf 6241755149) (lf 6241755149)) (node (lf 13429788193594113032268) (lf 122609103339594) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 918820095555379332) (lf 3383707) (lf 9002893904764476096550) (lf 918820095555379332)) (node (lf 1098979476094877844) (lf 1080976068271767576) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 64327135158341) (lf 105012755791880) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 972870983906312200) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 900825489529700416) (lf 8117459206319666413624) (lf 14429642899)) (node (lf 532543) (lf 1080949679992766492) (lf 532543) (lf 532543)) (node (lf 50033349713947) (lf 1004411578487455764) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754468896988) (lf 7969732107153134878732) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1564833) (lf 7895909104260166680592) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 9298239977124063477814) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 1004423674591936554) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 7453223277486374420500) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 945846087204700196) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 981870486713761816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449731147) (lf 927853679062138956) (lf 7449731147) (lf 7449731147)) (node (lf 7584211049) (lf 134153237332072) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892968591) (lf 1080953530431176720) (lf 882798990016872490) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 1135024762163740696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 108864469516296) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 101162049536008) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959644171) (lf 1080973874818842696) (lf 107759119401020) (lf 3959644171)) (node (lf 17248559265) (lf 7379562416274619760686) (lf 17248559265) (lf 17248559265)) (node (lf 1810525) (lf 1004400584444756004) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 7305676342096147333132) (lf 2023647) (lf 2023647))) (node (node (lf 270365) (lf 7527091316375616405520) (lf 270365) (lf 270365)) (node (lf 7047159881) (lf 9150503897146556252218) (lf 7047159881) (lf 7047159881)) (node (lf 7852564517) (lf 882810542673657912) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 765693307493105684) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 7748515297854340235284) (lf 155659)) (node (lf 1351717) (lf 9150449830861283524624) (lf 1351717) (lf 1351717)) (node (lf 99740291233316286277107722) (lf 918839882737614912) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1108016365720617126) (lf 14966128700) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10403029131) (lf 3211625) (lf 945846088681275428) (lf 10403029131)) (node (lf 63225610002451) (lf 864793387331960856) (lf 63225610002451) (lf 63225610002451)) (node (lf 598033) (lf 1080977167783460942) (lf 598033) (lf 598033)) (node (lf 16846315731) (lf 81367887151112) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 1134996726765027356) (lf 972875381952970802) (lf 14161207443)) (node (lf 2039993) (lf 8855274910680699322396) (lf 2039993) (lf 2039993)) (node (lf 66526426882133) (lf 1004403881369075724) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255266907) (lf 1098989367538040840) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127537679366701088780) (lf 138549404860500) (lf 891820485338775620) (lf 85837127537679366701088780)) (node (lf 1026932878649893058) (lf 8855274924974350483510) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139103053652125) (lf 860285396503117862) (lf 139103053652125) (lf 139103053652125)) (node (lf 17248952513) (lf 891789696731414540) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1098959680724336660) (lf 1089541)) (node (lf 1515687) (lf 927820693713305616) (lf 1515687) (lf 1515687)) (node (lf 5167996997) (lf 9298276011418640646208) (lf 5167996997) (lf 5167996997)) (node (lf 16846250187) (lf 1004413780866187334) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3252619) (lf 828753597881057318) (lf 86321394720907)) (node (lf 12416606357) (lf 918844280247222296) (lf 12416606357) (lf 12416606357)) (node (lf 1089990970954113218) (lf 1135026961187029076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980549875) (lf 90166933094408) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981046451145187332) (lf 1080971125167358006) (lf 972878680487854136) (lf 10182981046451145187332)) (node (lf 9224227823600260169882) (lf 9298059818845317169180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762043081) (lf 1004392886789505044) (lf 136903762043081) (lf 136903762043081)) (node (lf 8658067517) (lf 8117234002149041668108) (lf 8658067517) (lf 8658067517))) (node (node (lf 990878240020267148) (lf 963849490866044944) (lf 1098987168515031110) (lf 990878240020267148)) (node (lf 113812943986823) (lf 9150503894947532996662) (lf 113812943986823) (lf 113812943986823)) (node (lf 942183) (lf 1004403883382341674) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 945832894541742092) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 801730897652367396) (lf 13221798021)) (node (lf 352293) (lf 9150666003643397701648) (lf 352293) (lf 352293)) (node (lf 6241755149) (lf 1080973869248577608) (lf 6241755149) (lf 6241755149)) (node (lf 16175194347) (lf 990907379560972370) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239499) (lf 89620667195420) (lf 9002956955159259398182) (lf 3154239499)) (node (lf 31339772796967) (lf 963883575726948376) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672078421) (lf 105014366601224) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 909824986230177800) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 105564055699520) (lf 8117513249515194957880) (lf 963870385950048390)) (node (lf 1581247) (lf 8855419025868775440412) (lf 1581247) (lf 1581247)) (node (lf 12765696388745191309338) (lf 1004421474092253204) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007727) (lf 6272640659568023879692) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 9297861653864642740240) (lf 1564827) (lf 1564827)) (node (lf 5973286983) (lf 7600923351756606799930) (lf 5973286983) (lf 5973286983)) (node (lf 1990851) (lf 1099000916034355242) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 738671709728833556) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3490139) (lf 1098968476816998436) (lf 13745036271621)) (node (lf 11745419407) (lf 819750793317302296) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 9298086866831360507980) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969257) (lf 747674506507681800) (lf 8657969257) (lf 8657969257))) (node (node (lf 1140957193) (lf 100066497314840) (lf 990885382684377130) (lf 1140957193)) (node (lf 1515577) (lf 1135039055815114776) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788950) (lf 115461539381256) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955257345633878072) (lf 111055640952840) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361547) (lf 927853684363739212) (lf 990900775847247932) (lf 10537361547)) (node (lf 614467) (lf 9150485876150976970798) (lf 614467) (lf 614467)) (node (lf 6241869853) (lf 122606552842276) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 9002776796880513089548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 8855256889685120040976) (lf 4362346513) (lf 4362346513)) (node (lf 119310502125765) (lf 1080966172667183162) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 945860937456959544) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 828743699323617300) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 9002893894868871446548) (lf 1204357)) (node (lf 15369281669) (lf 900799095949033488) (lf 15369281669) (lf 15369281669)) (node (lf 129207314784459) (lf 9298077853035035983936) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860044900) (lf 1004411581708681284) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3342697) (lf 9002983975657512042532) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 102260219002904) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728595) (lf 8855401038958056620110) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 81370839941128) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 918829992434565166) (lf 9002893911361545863218) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 7527136358968959959068) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401625) (lf 1004410478438940684) (lf 5973401625) (lf 5973401625)) (node (lf 16980599019) (lf 1098997064119549960) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736230924) (lf 1117024659922944112) (lf 7969939303522319876164) (lf 85837127663781805736230924)) (node (lf 1026932878448541828) (lf 7600923349557583544374) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1135028616763637916) (lf 105014501015590) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3195139) (lf 1098955282677465100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 7305658340891777351716) (lf 4630585349)) (node (lf 3959808043) (lf 9150512881256066826256) (lf 3959808043) (lf 3959808043)) (node (lf 5167996997) (lf 8043699260418551283784) (lf 5167996997) (lf 5167996997)) (node (lf 7584178253) (lf 108864469794886) (lf 7584178253) (lf 7584178253))) (node (node (lf 112709673787525) (lf 3506553) (lf 909818389160493094) (lf 112709673787525)) (node (lf 16443138197) (lf 981894675969933336) (lf 16443138197) (lf 16443138197)) (node (lf 8929206034056095482002) (lf 8855419057754612645974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 91263491948552) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 918836589504331834) (lf 7305793459875714990136) (lf 1237015)) (node (lf 4094124061) (lf 8043699236229295472668) (lf 4094124061) (lf 4094124061)) (node (lf 136354006221000) (lf 1004396185324437524) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672658288700) (lf 6272631652368769122316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 1134986279256260624) (lf 9002984000946279481426) (lf 221207)) (node (lf 127008023109831) (lf 9150512902146787754038) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 1004410480452206634) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 9002983962463372509196) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 7453313358275015016484) (lf 4764803079)) (node (lf 499749) (lf 819740897712504856) (lf 499749) (lf 499749)) (node (lf 121509793800333) (lf 9150548940839411433544) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 1098993770618060882) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 828755793951522858) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 1135020364117164056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 105014769303560) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 97863514603528) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48932092846101) (lf 1116998271643877440) (lf 990893080071340088) (lf 48932092846101)) (node (lf 1581121) (lf 9298275991627431346204) (lf 1581121) (lf 1581121)) (node (lf 138003407855819) (lf 1098983322371915796) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 7305658327697637818380) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 7600842263873569800208) (lf 1826967) (lf 1826967)) (node (lf 48933166964745) (lf 9298023806540972556346) (lf 48933166964745) (lf 48933166964745)) (node (lf 860261) (lf 1004418177570586674) (lf 860261) (lf 860261)) (node (lf 3490079) (lf 7231871355800711905300) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205143287027277830) (lf 3408225) (lf 7969876235535350530084) (lf 9740205143287027277830)) (node (lf 131403384971407) (lf 927837185984806936) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998018190) (lf 1117004865827668044) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 76969840574472) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 112161125400600) (lf 8117450191423830261802) (lf 87970662170764)) (node (lf 66524816023577) (lf 8855220867485170778140) (lf 66524816023577) (lf 66524816023577)) (node (lf 119311441748119) (lf 12818645000) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283577) (lf 6979813384) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111123) (lf 1117004865827602499) (lf 990902974870536252) (lf 14698111123)) (node (lf 1663171) (lf 927837186387722286) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 1004411579561197604) (lf 6241820749) (lf 6241820749)) (node (lf 8658067521) (lf 801717706465624076) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329821) (lf 837748701165731856) (lf 12953329821) (lf 12953329821)) (node (lf 118760746303684) (lf 9150666026733141884986) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986815079) (lf 1004423675531460664) (lf 7986815079) (lf 7986815079)) (node (lf 3408175) (lf 7969822183543728963604) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 8117513229723985657876) (lf 1204359)) (node (lf 12282355879) (lf 9298059812248247402512) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461643) (lf 9298086860234290741312) (lf 129206509461643) (lf 129206509461643)) (node (lf 13282196226605860028488) (lf 1004418178778546244) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7453250302387237781643) (lf 3260781) (lf 6789167522324991524902) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 900825483422728216) (lf 16308953267) (lf 16308953267)) (node (lf 63228026216531) (lf 9298239990318203011150) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389332) (lf 828752495148040200) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46731190509587) (lf 1080959579020197934) (lf 945853785262669874) (lf 46731190509587)) (node (lf 94905178124558541550600218) (lf 9150449837458353291292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901717) (lf 1004418175020449804) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 6124985642184786214924) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 702640708586242064) (lf 8117540277710028996676) (lf 88521223348365)) (node (lf 47834057990151) (lf 9298023804341949300790) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827031) (lf 1004418176765280294) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 882782499758440460) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 765702100633337892) (lf 2483200005)) (node (lf 129205167022219) (lf 1116971880478834704) (lf 129205167022219) (lf 129205167022219)) (node (lf 6241755205) (lf 927851480038883400) (lf 6241755205) (lf 6241755205)) (node (lf 1024113) (lf 1004418179181199434) (lf 1024113) (lf 1024113))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 91266444918822) (lf 7526974222789667537028)) (node (lf 16443023509) (lf 927853678659469336) (lf 16443023509) (lf 16443023509)) (node (lf 48933972369429) (lf 9298239996915272777818) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 93462515236872) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 981886984287633466) (lf 8117450199120411656248) (lf 5838675991)) (node (lf 8389140541) (lf 927827290783072284) (lf 8389140541) (lf 8389140541)) (node (lf 51133398278219) (lf 105013293056020) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946164) (lf 7231862344203410636812) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10551816850932691550222) (lf 7379400270195359711248) (lf 990910672257384536) (lf 10551816850932691550222)) (node (lf 7896134315035445444742) (lf 1116992771199762486) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876131) (lf 945860936517435434) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 6789140490831622602772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 9002839860469435924516) (lf 4765048839)) (node (lf 1433647) (lf 918820090991050776) (lf 1433647) (lf 1433647)) (node (lf 120960038027404) (lf 9298140907827865796680) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040714415) (lf 1099000919121363032) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 918823943845543952) (lf 7969822195638356869162) (lf 11745222795)) (node (lf 135801968418983) (lf 136347495596056) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 12818284552) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 891813885987192840) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 109962102210632) (lf 909834881834975292) (lf 1269787)) (node (lf 11806492703664705601568) (lf 8855256906177794457646) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8191345281055680184474) (lf 1004393987374891044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 9002758782482003574796) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 9150368766067990708240) (lf 1318945) (lf 1318945)) (node (lf 4899512329) (lf 9298059835337991585850) (lf 4899512329) (lf 4899512329)) (node (lf 958565) (lf 122607492726834) (lf 958565) (lf 958565)) (node (lf 3227941) (lf 765693304540315668) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2885787659) (lf 3539297) (lf 7969885242734605287460) (lf 2885787659)) (node (lf 1974447) (lf 1135002771930857496) (lf 1974447) (lf 1974447)) (node (lf 925775) (lf 8855419052257054507084) (lf 925775) (lf 925775)) (node (lf 8255332403) (lf 945832893064773640) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 117660831105048) (lf 972870984980430890) (lf 3422724115)) (node (lf 12953526455) (lf 819740899725983772) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 860268902083624972) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812229816) (lf 972885277557686280) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618171440365453450) (lf 1080977171206242382) (lf 1098993765584617532) (lf 8043618171440365453450)) (node (lf 97926090784102505085681668) (lf 1080959575597416494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 1004421475165995044) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 7305739392490930634764) (lf 1056881) (lf 1056881))) (node (node (lf 303139) (lf 9297996761853464100880) (lf 303139) (lf 303139)) (node (lf 50033081294923) (lf 7600959383852160712768) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927719) (lf 1099000916973879352) (lf 7449927719) (lf 7449927719)) (node (lf 3277107) (lf 882786895388966932) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p38936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82c12443c586ea0f121e0c37507810ef61ba83bc877f0dd41df442786ee109a214c377085112d61bc84b48a03167c2804369869e0da28efc65323bd15962ce85648ac316742b0455f8b3a157a2b1c59d0ac5475e1bb91d6a5cf0dd497352ad86f24ab294ac20b2529484e2cf9212a4470d4c91152f7809a213a97ac15b10f21f0e45a87c28fa31f440df52f39012219e43e8866900f22d440352f18d4a4bbe1c188391155431e07f92aa9faf3f5c86352eda142094c7aa52eb84d6025412252e98f7a22aa973c0690c1a0f12972c20d0e361c5415540e381c6037c016438386d60e0a971c7830b4d49562439254a5c34b2c33850c3a18612f426b84d3201d430e86184cb098e4042861d01d09be465a7ecc7190b1a1d02259c37909653f5e7eb8fd909be430a7ebc4cb098e3f5a96fc33d25bb15ec95d52db83ca0ccc96cc163032146662659198a5af137c265919a8f9b1dec28f857b258a079c43f8191105e1f3296ac19104b6063a95dc1f325754b4e24c854ca5a31c6c19452cf84760ca2952d2a520ea3f0c2629078a59b167c2984feb8a3e048c7f59007062a3f8a965c6510c9e174a964c1e70af61dec93b86e5258f21e4459c8b511654b160f3857b0b4d4b0e96192c50312062c73552c59d2a061474152c39d1e39dc0c38ef4a583405c8d184bf2339469e81691a7099246ea955c36b008204ac93d838289671a4c2594b11a5562c7c1988b10a19f167c36883b10a09431e7ed90cf0992431a95fd00d22fe13248b444b3822a12ca95ecaab06622a6a95dc7830b4e49141af52b986ee18cc2e952b7808a481290bc049242d0cae1a8832a872f11441cb52b5809e0e5a959c10b09694ac62cf8534a55f0aac016823902f20cb2956c59d0b3e12ba305c60b0c0e1dba14bc205052d4aae19b833d17a94aa61bc810b09654a9e38d832aa54b4a947e484c11f994a9626d84c9211948f63c3923ca5471e241b452a186f212ca94fc5f900ae186c94ec075111722543d8c8730f6119ee065826685ab180433d82d50b6a08743d3888aa53707d42c79296865b0d44196529986a21c6c196529782e206b294ac633013a091a949c5db0c354a4632e86590ba50dfe1b5837ea51f284c0528b22a51b4a348d083d923194a361f283cd23594a2e53580a513694a1e943815902aa3c92943cf8502a63cb2942d285250e10dc7ce528987ca176c1c1528788764a167d5844b1f314a0e75e8fdd02aa437a940c75d0ea61c0a93fc03d24fb17841c2483990e620e23dec8730f7949ee41d87bf90421efa93cc5c10b861c9a93bc51f0b4d49d63c48742a4e71ddc1ae527186d611042f08380a4df493c3c2876ea4db0dd42d0859f078949ae0aa84d702551fee45d87faa4d3037407b52678bc6177c83e5265822a12da16bc34b05ad498e3d58832a4c3142c28b8ac0a4870d1c921525f806e0e0292ec50b0a2e2b82154c02d23c60aa4174525b8126109292cc17302de109292bc59f23ca00b40b681dca4ab124c23f8a20a4a7208c3fac8c70fe9071e0e381d901ed494643b87c991821f22927c7170e2a174a063c62b0cc1030e0618015018d49360498426a4971c642c68742a49305942a744758b42039c23a5247812610a2922c82b10f721f443d524383e60d82920c04523e600b291fc3510e4648f6327876e836316741a887250edd06be0d781c1036148ee26f80ff025908462ee8210a473180c02f83a8a46f01cc90fc7dd0f5722f43d551fd842a08cc10a90590b7e16e4127921f23fa437a382c1ff0fb60842380c7050eaa1c0291ac7870e7948ce0ff8210a4631c6439e522f8e621374353522d821200b2915c0bd0332067c0ee5229906a2276457889ca44f1ccc35352258cd61862910d2212279488e36a814d05d148861ee9152a43f093c12c90df01223e1290ec1a50269486e2f2804109be0e1290cc5cf0b76485e22b8396a42b132c080812ca4271b540a68502a423079c0df85a70f9e231c43a520f8fc21eee45087baa41b153c0df886b11821f42905c0490725482609f86bd02ba1bb4903c7c510fa22da902c091017900262198008a4070ddc319809d084d48060ac86df136947ee80682bb1fdd001e003800523f547fe04891fd84d209128f9c107020a07723f3d1f30fcd11d632f8474a08b09448244747a08a0944832439186e60e423a2c7450ea61d1a8f6c06700590026004800323d947ee33b82968fdf168423a47a78f4e1fba8fcc7ed108b21cc42248499176212241ec373072d1e563ca883ca3ef001c00085fb043547d641e91f391762232427c373109d47c631286232089216641f884a90271e9c409479f8f3e21628f7c0090002223e2fc83a68f331e6444747ff8f3e1ffa41fc799107d47b6311840c872b0dcc1ca47e9917a1fa2427c5eb072d1e8e3d1884ea3cf479c7a551eb91761f9a8f4c5fb0c35479e2f78f9ea3cb051c0a5802ca3c705240a2802ca3c31c640b98560a3bf1674208847486bf0d1c1af51dd8a42147c2858ae4a3b7070c0e581aca3b32b2428b8c7ca3af05bc0b98428a3ab07140e681aca3a7474c8b183e722cd474e1ef83dd1ded47463ad875302e20caa8e7c66b226547362498a12a397122450d51c980c201940ee51c5809247128e3d1c7239200c401a8f1ca393471c744803b1cd5471e0198039007e39b28e2c453072d) (ReplayFast.packedGroup 6 0x4f36249847f146d4f2e32f80e708ed4f269e48a4f091a28729e4c493091e3182916c1c523aa06ac05d922ca78f0cc411b9324a78b0c7c9de835ea78707cc9e0c23706621c4c0b59305277f0c7c9dec81710494eee9d68c84a77307dc9dbc30b25454ed624989de96f30a145bc53b3a4a609925f5c1f326092de63c38b7926e628dc23d936714552de62408489050609fc3c38b79276a4ecc5f5871b0e86163c9358c6ca76b49ac60e4beba4d62faa5bcd26b16f14ece06581f10f0e0cc411b930510461fd413286490ce14cf62c4933ca6cf163c9b353b1a76228dc23e8a1ca763123c2408c46a75f11ec244848514294eb6243848d18754ea69d48a4f090e28aa9d5c171254d4ea6244849319094e9e9cc817d26da0cb29c8c1630e2615bc18f939103254e9640482d6a747015410e53a1a72206429cfc14505c94e6e2bc81ed27354e760a68504a7371484957c5a7255e1cda9ccc41902f6158a9cac41127294e5e0bb81dca72b1d4c3ab93938ac607343f753918f9620729c7c04501794e360e68562a7171e6444047b78f6e20ea9c4c84d0f354e1e30d93858f3220ca9c1c0ef1f654e060fa9268a6ff1484971537d813a09129bdc33d26bd4de63e1882706c14dde31987eea6eb1e1c9b353138e324c4a9b9c78724d54dc61d78472a6df1f240c9536d848a09043199328a6d71c5c123536987560fc29b3c74326cb1d7c33853638246063a9b0c86b10ed4d7e1af819326bb1f2c415535ba6660e0a3cec0b524ad04e609d8139052e1ffc3ce535982da05bc0165357827a05729aac17125314d4e3aa875d0e854d46366876e8d1b1a343b7534f8c9a09929a6c61b26971e643ee53498e460cb29a3c1630666064a98ec34126394d160b1870b063d4d0e2f58394a68308dc18f533f90ca13c299ec719267705cc989533983ea02e4934533780920e4299ad23326671f9441d5331a3c60baa997c7250ac94cb6361814309e14cae1fe845ea65305f42b153278f921f42992c16b0e260c7a991c2591ed14c8615282e4a63f090494a80b308bd4c763bb835ea63705cc2b153198c1a0f0a98bc1cd01ed4c560b285750e12153a989c4110ac54c462088474a61f1044986c17d0e4a158a985c3ab08e54c261d584770eca1412983c1e510531e041af47f38fe620a2982c78306bd4c0e9288192a603058c0c952ff8126031297ec74906bd4bee3e2882aa5a7059438492d2a59f193413352c98f3e20da960c7090a994abe4548876a53f02e40d4528988c211742088594a4ff02743f7527d8f421f5a93bc65308ed49ce2f292f0a4d7194c338525f8756141291ec775247716042d3522f903e21fa915c20d255d4826022922a85530d4c15442d584020b528ffc3d9253d233628d92089197147c96448c9a1864b02463c03324d523163bd92769183177c91748bf8bce489a45ec355259d22ee226927e916b00dc94448af8e2e48f21cbc377072d19ee1a6867a91470d1c939488f86d649f243ec36b24bd21ce1b6888e842307fc108486f808248ea417c20b23fd0a4e102829286c30d1c1b04265869a09921d1c36d07450ea61b683a885b30d2c16c421d8402087210dc2010435099e1a6826684c30d34130440d86de103218dc3490635098e1a682628533081414c4295840a0a521aec34706b90d6e1a3835a86b30d1c1ac438186d60e021bec36b06f90e161b58384894b0dc425243a586da0e921d3c36d074d128e1b884a28fa720bc3e9482d905e20b240fc82f103d202e417880a837f21f40df47cb90fa1f2a410c87d10dd1f1643e87c48023208400847e590421f923dbc8210f6d1ece41087b29007208440147a190e61e8242dc87310b51fe645187f88fe7228c3f94861916a2182432c8b510c922a646088be90d72304435485f9182217a40bc8c1102d1fc646087f0910b231c44247a5918e1e92434c8c710d1218e4638862902b231c40a4805918e2012450c8a11151203e450880e90a722bc429484d915e21323dac8af0f69214645e88508fb322ec3ec479391761e4a42bc8bb10ad1d4646687509113232c3a8488791921d42442c8c50ea116d644385b4910722142da4881910616d23ecc8810b691f5e44485b4837f1f5c0df47d58faa06fa3e9c7d9037d1f3e3e981be8f4b1f3c0df40118f4a00423d0c7a100211e763ce80108f371e6c00847978f2e00423c9c79300214be6026883c86330d2418c431d86920c7218fc349063d103e1b7840e88170dbc20544a786e2129a975c20b25d54b8e0f992e2a5a30d4496852a3869e4a8a90bc373242d4ad61b992b4a573082c95c52a786a24a9a94dc0b925354ace1bc92b2a4871e0c921525986ee496292dc37724b549963499264a48f0ddc923521b86d6486a926c377249948e61b69238a433012490c520b86e6482a8f0c58d23c109e61aa827888f3168423c424184160902122c20b0489090e1058242a38b0ddc8e2439386e60e4a2aec59d0ab90e3e1b9838e88570ddc215442586ee1092211c377084511ce2d0847288e3168423844778b4211da173c35305cd0bae1a982ea85db0d4c17644af86f212ba197c351065d0ca61a88328864f0d441934229841208a2123c20b048d12de1bc84b689630de425843c386ea0f0a283c59f0a0d14162cf85048a07167c28142e586a60b92174c35305d10aae10682aa8493)) (q (ReplayFast.packedGroup 6 0x10dc99a887c9c5b36b41278dc89c2b3854a1e8e2ca8871e6430c543d86a2093ca17929519ad50be3b183510eda0d4c1aa942f0b8218d4114801d048150be1a88355049e090c66b4e2d999e3856a10942f1c2a35d402183e5287a38b421b8381288320eca1fc7e5042150f6a108dad288150bea10876d0eb60f64a178d710ce20fd43358441187150be2fc83d900ae00d410887db0fc61f743ca87b10f3236f64398073090618626d6c35106aa3626319809d04913596539942106a20d4c1aa942f0b6e17542dc85bb0bde17ac1148051003a007c124943d287e35946c4824f1b9935961a8835305560d541248dbd1aca093c6d6485ba466216c2524dbd86a20d54124876d03b2510c6de8d851b9200d431284772466109c3ed8e45109211940459445886610326dec36d0cee08141e3835106aa09242fc94490f2a1f64a22887308c6188c2138dbca8930f1c4469224a88f00d410854458bf20db4a1c544386a20d541248d752883093c6dc543f94e650bc1aa83530b6e08a40098390a87b333c1278cd6a8774d2c30c54398c4a1f6299fd1d9267e2b0aa1bc629081950d65649425a84a2eba696c035006634b2a19d2a12863005c41e51d989ce14548ec542f94e60d441a98355256a20f40098017009a08a42e182ab045e0b02a12c2f105ea3052421c5d928491e7e3cf8842a69b17749a68210a85b179c9194a47948e145c4da542b81ae06faa14c83f0f2d509e4d082f31349503607f940ca84b19dc9fa485b90b61f8aa11c6810fb150861a98355283f18340348228a83b00fc0a9940ca837170400e8228a833010c2f493350709505e3f292329b4b1b6429d4d8d8e52166a6aec15900e929ce5398d5d1b4a093c6c653f58db6135c35252bd856208ca6d4c5eb242d36965398d5d282a4fd26cbc6870d71364e1a883531b1f045434982aa9a63012441e4d0785ea2ab2669cc2b05ea2e72539cd07282a36341188d9306a21d6c1a98769069e36945398d31057e0acc6d486fd1b1e365c36e831517222f5417892bc94e7341ca0a8d8d0462364c1a88353069e29cca0b82b51b1e365c18a8cd302a62a04179833f257a1acc54e54179b4a341ca0a8d8d0462364c1a8875b0ed20d546d486fd0dba334c0a98a7d046e2a6a539cd07282a36341188d9306a20d541a78cd302a62a3c11b8a72a82b0d441aa940ea827054c8ff4d079a0e096c6cb53f782564ba435252f3a7ee48ca16cd2f305b15046335861ea81f0244120540d8256483c108540b87b217e402b83a8a81300fca03c12b280b483c9195403879617e494954018ce24ffe1aa834f05114ff627a92a8a7f71a0408184a4a7f31d6c3b486fca7ef1a9445087e0a7eb096468353db8a364f6a50ad3f5092611fc50a53f5943612046224691895a141a346c6910d194fce3c987b902554fc604b808d08b94fbe05c81f503594fb601a85e727d701d49f4d21f246547b60ee810f23d94f9e1cc83f4a7cb05f43928560a55f1dd495753e381b2036c01653e182c61c2c18e42d98d86050c16c53df868608dc9a253dd8b02064a9edc13f0d7a13ba9ecc28b0d2e0b229ebc10f0059202e405887ea7ab478c016829d05d14906048820b248113ce279848d08fe311a9e9c48d08fa2d029e8c47f16554f3e0f381650ade4c0e98185a6a723079c9c853c985ea04f435f82d898fb31f456f851d1575315e9d48c56a77714a42938a6aa75314a49d453b7829a141a9dac56d14d905760f6815c98af4ed462b852b15694ed628a851715754ea6293851315c94e0e35e86e8a3274a1421e844d23254cfe29591d8821f044c08781dca60b15f42bf856b16a148b63208aee990314a42908c5098fb149c28f8ab297cf15f42bf857716952de60b881a6946f122423d8a3696eb0d440b881dc933305c4196499782e6105c2b149779922120451f48e989023072276c1cd073211bc27684970abd18e62bc8521257513ce630847d193906f62798493037a2de49d493c9279a18e447489fd267a292c51f85692772283c19892bb0a4226d2475c21f04f123a647588e90b1e1c6c0b892a70e861d14344875708ee1fbc1d684130d6e174a31cc4f316f206f49e693a9267a038407280e7276a192c24981c5039a03242c788e911d6292c31c89fd245a4a9a31cc23704ca1fdc40b93c7276e283a279cb79037a4f349d4858f132e266427981cd038a038407291d5035602ec098802c89e72de40de93cd27524cf465e8a4f0b1e4f2431c846108be105465884f30ad24f2c1d583ef1972142c9c18f128c7307c499e8cbd1332265c05980bb09e611d49e5845308260ebc016816d0c720a849534639a7960eac65c83990cbe2fdc123827b04f230ac10f833107f62f14982850902861b0c99f882689e707c45c4937726aa2fdc9e093b9185506f65bc81bd27a2037413e828117124e0461580b9015e07cc642937726aa2fdc11b8331278232f42c6844521dd06f65bc93cf0b42037413e8281270202e4057848712ee2dd460a93bb0c9607cc9bb935517ce18e431e823706624f049828c81104e208c8f088650fea205424b826304ca01640dc81bd06320b5427984770eae492a279c399075613cc63e5377848a195c9bb53cfa7a22de49e681f5090e11fc9e78c6ca7a32de49e681f5193a11ec64293cf8b1e02e48ea80f6a79b4f3452784811939) (q (ReplayFast.packedGroup 6 0x1c6c39f51e78bf64e8a729c5d5005e394c8f38e86a43717e41ec861aa3cf04047a6941d1f1648cc3ed87e30fba215c3de8799025605547db830f0a6e139c25285af1caf0fac91247978fd21e5a729ce0704b23ac2703c44907d630ca42dc43d081910062db802f0026398c7038401213a09647dd44018802425412c8fb4880300bc00a80130cea04042dc85d50b6e395c8f38e8510b6486c9af84a5094e139c29e83c308523e947d684011ca5216e08080571f4a0f0c273885aa6bf505c42e521b83fe19d408083710f260044452885d2435395e12c8eaf0cea040472b84a510ba215c3df88a5242a1a9c46081810e52166c84c4e5784b2139c1e18e572101486e25286a509ce1b6429b4e639f9e09647984e578892394e1e98c329c0f381c1e184e71cae3eec74281551ca5395e72b815504b23aba72bce5304b24272729c1010cea129442e87bf0255381e7038fa504b24202703ce0707ae378a703cab302aa378e75782591d0937763ae87551b931adc39f4db9813602741964db18daa4eda01dc03b006a39e26c9c5e9008648ca6b0c1e526bd355e6ee85e91b71354ea02812c9a97040c34084a69a2320846a58d11049e50546d84d4b84ae208269fc15500e934d61f28074917320b445c4bf597ea15bc5894d1d8efa1ba445c882d06c1340e3be836080b308040418059002133fe02288bf821604d2453c5b90b921ae231bc5af052d0d161a286371043340c6b6941504a2358231bc2b3117e364c15688210c6e379c69d8def114e378a31bc821056622fc6c98859040218dc68a8e1d1a863804a0a83710cea393c6da88a50c4a1f642fd8e248c6f2164100836b0c6e352c67f8d3f0cea131ca0a87331a6a1a9c31288a50fb217ec6a946378c6e394c68e94151b9209447064d1d9a22229e72788ab1072110490d463790b208042fd86dd0c6e19d468e8e07282a09446df463789be0dac35288a51156229c3ec88390f32486c31b861690430ab415a82b3117e0d146c988211aae395c6fe8e630992399c67d946387ba054c9555457a3d6086a665c6dd162122fe45f85d90bca389245fc3451042176c73385db056a3612410cd71056a38a21a2c20f28ae208445f8ccb1b26354c729947509920404021923328c60d12a3acd931ca6132408080431cce0ac46fc923328c71f8c3de812b02a633daa2ac017004a0302a29c01d01814b2600b8025017d489e1c1921da5921292731c0f928c5233600b8025018922de02a83df28b920866658e24868b48cc33a84cb02020dc442c8201068a1f6c3f187e110ae1ef445084a5094e485409586a50d4e146c35e813f0e1215d40b281e10ee61bb446688b700aa20840df8793010a153a038c05502a601c2727c4cb0cea489a45fcccb1c4a010c45f8d29a82e22b245fd4530ce60adc6c98e4f1a3a34a468884c7117d393ea298109056e364c7278e671c1a19cc45f4e4f808a398c02284c709b248747274e639cae130490e8e629b7b015403a4ccb90b208042fd8d7506d6010c66594530ce608443ed87e30fba1f6441c879910b217ec1ee83810c6e1862665cd75041e364c6de8d4b1996131c6ab82b12843216410c82329997010c1b58ccb288222d26dcc04304221f8c41c8db89b7b35d402182110fc620e46de84df1b7136f602188590422364c6de8e57056237bc677805507ca50f26dec7e3107213246dcc3dd070535d668a941528a935961f58dbc99d7015ca274ce78f3229ce2fc866b07a2186242ccd7510b233ac6b28a732836339c2ee94210eda1d6c1aa834f0ce20a24075824f1b7251ce2fc83d900ae19aca36c073285f222c30c4d6590b23594539946d198e114ca17546d94e6506c42c824d19ad38b6371861a99d7339c6758a7310b235d42ee8d65085a5084716838110761f946738859042235d2675ca732836515442c4ce790b200d401d80431aea3594539942119c6331c67383d108a60024675544f88ca0e9a6bcc157025535d642c8a73049e506c6e44859a8ee51cc6ba400988ca002442c91ee9aeb51b40008d6514e650846c28d75199e513c1ec8d711af251d2a3dd47b006e00c468a547b99c600f466354018eda1d6ca00546da8ee51b46b28a732842506ca398d851aea35c46b08ccf07a2015c6bc547794e608aca3b54798bf21862a3bcd0328ee094c6b05477a83629caa3ad41b1ac151ce1158a729af310b42298d790c461194045887328e32164206546f80260e52a36ca7328da08ac6c2546d8bb635942168a73284238b41c088330f3220ec3d988310f2a08ac6ba8ccf1b7b015c2fc8dbca8d700fc6968ccaa8d31a1c9505333a4664ccc1c0544f8086513aa33cb9305ea3022a32c5c90491518e080835106a6364c15586891cad51869318382a8bf01fc0408db51b5a3862a2ec0370706498c0394d6594e608ac6b2545b908a1f5aa2cc037107620cc3d9879900ea0bd4949541b86a20d4c1aa8e158486506c1204d659aca3854a2bd4570bba176c6b854579c4a17a46c24e159aca385453954559b6a092c700545386a20d4ca28c1090555481e903815aa89f00dc667544d91421a92a25c551095d431e26f90c6a6b7010c9ad9232a893015c03a543d807e054c9f5535b8fba1e64a014e45a6b648ca71bc05702a601d2716c3cb07ca339a70ace151c4a361467b94211c6e0f340218e2d1c8a) (ReplayFast.packedGroup 6 0x352e67c8d270946389c09281db0392168407b80ef145d04961b98e6901aa167c2ce8d4b1aaa049426584d709ba047472a8e5d1cc2499495684b10a66377c2dd9219002e0fbc10283971a4e38e467c8e4706da015c04084650f371e6c9a2c84d0b31352e73481db0b3e0724a418e55098612f47308e5d0a6652fc1f78d2701ee38e467c80ef10da1194a538e4690db167c2ce85a11462126451944a39cd252b4251886d291637ea436c86d1cba21be3ac876705de5202436c4a30086361c0208d551cd21794a55837d106e2284a458dfb0dbe1a9433b82b31bbd207e2a38e470b6752c42d9467fa962372a2d9c45529250216042805b081a16cc00844a381aa128c36c92b10a563972251ce69094619d42f28385289a20da251c4a31cd217941c28837114220c43fd883b01aa33142cf859d1caa0de49328ddf296a19dc3df85e506d621bc07f86a70d4a07840b2867f05320a5c2ba854d067604f44368871100e207c3e993c900b24d12251ce690bca0e1441b88a110761efc2cf859d094639541bc92651bbe19dc6a58e612906355443785810d4d352e7348837114220ec3df85e51a961ca42cf859d06f249946ef94830b2a35540c0886e9a9739a42cf859d06f249946ef86770d3e1b646518535296d128e73485e5070a20c442b8675094e04046aa84a31a96377c3ac8767296e4ac415786fca95b137c26394ad1aa952fe3b087590b3a115c39f8590a97b14fc3988caea9770afc6c354b9859e377aa5bc59d0eb21d9c72e86fb0a2a32b2a5ad4831aa952ce2ce8b4b0ade32baa58c59d0b4252be04e86330855529e22894a6a95303bc4e24acf803a02f206acacf03b607242ce94b11caa035469380f719f203bc4d884991359525e077846513550356a588e550b3a525c06a87290b2a52a422b81a5295e389c2648d54a96352a4a4b94831aaa52c46938457295e32dc71354b18b3a4ab42e485a10b3e12c4012842b1c8e0dbc2e1801f24da38e4a418d550966377c10280f9292e03543948595030200e404081270f721e4c02b8cf8a95f1dac3ac94a38ce2528aa56d4831ca952ae1f18cf881ab0354a54d497159e1d843ac859d0b2252a45628ac10932395495686870e7d52a62ce85910ec21d64a468e27294e391c21e8d271b521cfaa53c59d0b42109421180150b7220f2a46d48d086e391aa52c47b08fe2b1aa4ccabf090e2b4a06ad4970ed61d642d094991aaa03542c78671294632dc713845708a2349c72394a514c2061470754a588ca38e4567850b08fe11f472e83ef1571528e2d08acd08fe2b7206ac5a115ae1dac3ac847f0ce22bba068c0d101aa1e4aa4ccacf0b3a520c72a949915d612645705499a9321acca515499959e167c29a8e5d23ba5262a51c7610eb21cfaa4cc51515bd525ea4b8e610b3a15b4a4c54979cc21674a4e949715d552862cf859d28e9527e15f873ca5d34ba4353549d8ec21d643a1549b85d20bac14f82270ba54ed69da856f0b022baaa4cc57915b5525e2b48ae0a92b16742d0925b2406524e69382531b954d3e06b934e959f167c2d08acf2922120414289aea923167c2d08acf08fe2b8aa47c7610eb24bdc39f548b8086522a9d9c0d70c9a4ecaa46c59d0b42496c2268d26996f137c2648e6928fe3952465c6bf119532562cf859d0b4232dc23f8c94a91708c46c354899cba0fac67954878976520c68f54859142224aa41c59f0b3a51f2a40c6fd256151fe34392aca8fb042c25852f18b3e4bc4a3bc6d90a6951d61bc9264a88b1b64958541790661e6441d87b310621e546b254059a324b9c68453f596964f4e2b68b44a7a31c940be832c8cff19fc3858298a63301a498c52c78af21a7446292c70dd14ede9e993d116494ed69da8a66a62f1e2c3814f2da70a1862716c3e10bb638b2795c1c1262d291e2958a469e5317649fa4e8380be086a73ec67d0d020c72731c78b0df6394e3b286709c9f129400683a892e31c642ae439b8a562b021c6c6330851003e024804f009a0dec2f5838d0716003c017839b12e2132c675cceb1e99381e187853a99d7095c7cb4971805e0e6c26588a584b2096c837439b8736398a29bc53b08021e2c3b7439b8a6e0e6c12c825b1f81216e2c881730b3517560b98564880314ec36485328737175478e8f33097a084479687dd0f320fac3358da50c3d003e2dc85d50b6e00bc00a801306e210041cd85371c0e3c7479981ff0cea08443ed87951092215c42d8f2b0c461f642fc8f2907820f0c23184e7094a003ca22485b8852109c29e84630946231c27383c31e5116d62fd805504351666040862310b514de74482591cd50e6e2dc85d50b6e00bc00a80130202394c33a85370b3239b41cd885d10ae1efc4528675242a1a9c46081810e52166c756439b86e2129425384e70a7a0f0c2148ea51d4e17e40408623087a30cc4b8839b24f9166633a810106e207fc12c8ceb094a129c273853d078610a473d8e7d0bf2188c29f85b51d0622843dd86a7242a1ca40c0859899d750fc42e45378baa381c29b48c78bf20f6402b83a6915b17e41ec8cea8f3f129c3cf88728a6f19d408088ad24661f6c3f187e110ae1ef445084a5094e231c90a86a70d4a139c29e81810e5215d436c85990a6e3eca456d3b7115a393c79e53b78cea04043df88c71e8e3cf472788a510ae12942738532a6bf)))) (q (q (ReplayFast.packedGroup 6 0x34ac68781ad0dba33042b78b5690db35444368d590e621d843ac873d00b61d9c4438569046234f437e86dd1969221e1188d5900b61d643b3859d1a7a1bf436e8cc08dcb1b945aa486d887234040238d510ec21d640e481d10b3a0ad469c832b035635043a1873517ea0c5469b809104821e8e13e92048e1f009400a813488731c3c21c94b104a634da3a8c66b0bfb03bc2fe470f84b210e438794b104a6358a387c43929621c3c3d1805b08721c3c3a8825329620afc6e785d7007a11341f0838110661e6436d94108ea3520ca58886d0ea2094c6e04751a96219d43a8486da9621e8ca5882531b8a51142eb886d057e373a438d385252521b6a418dc106d6131c45d883711421a7c3998db2903f4e141c047a384a636da3a8c2bf0ea11c3e15f94832962016c3b587610eb2529c39e86710ea2094c387475184a6373a387cdc11b8e1cc4261866b19651b962b78cbe8d330a2411782788bfb167c2ce85fc8cff119433c466d8bae395a313c3e510f917f651e8a49093229122d9c2bf0e7d16c61f294588873096c12c843901421dac3ac86711ade016c0ed875903921d9c2d082bf04621bf407b8e131bca1b749e6400987a200222d2c5fb0c31153e72c86dd1be1151e1e385328a8b17ec2fc85439abe4b9c6bb44eb83e61e0c250c36108d74914971443980b6352423584a11a8a176c01e843907960e04418879508ca231c66644a186de016c202876b0eb2167c2ce85a1086a11941e884a10ce2175c311866b0b3231144be8c99192e212c42487a3070e1e6444c87d7191e18543238673093e1a6436c8729255a1ae481144a1999a02840ed81c90b4203bc07b8a2088d7352402d8d4708d616842cf92e71a66333402a8031289a3534100808106de10142eb86230942223472b44a18f2612843ec44a58cd6191a251c3e5199911ae66680a100b61dac0ed87590392167407b867101de19ac52444058b3e16842fd85f91a664b9c6a343a18b3e14ca1cfc39f0dba1b6c6fa439f9cbe1b8c6ff439d8db2500a143c5b10b5a393a0c5c59f0b4217ec2fc81699b324b9c70b41518b3e16846d092e71c6504962cf85a11b564b9c71d40d58566376a068c59f0b4217ec2fc80899b464b9c71a40878dca01fe459888680fb167c23f8c5480b701f472e812528fe395406a87590ece016c730807f0972355404282bd0e05016e707812500b6389c6d4825b1a4d020e274846501050216295859f0a2e329a041c59f0b421484645407d824a016c71385eb28fe39540ed859f0392168429983ef00fa33e471c8d55009a020c7308da9072e349c07b8e4701de11944368a2e8107016c713812500fa355497b842d0b3e14cc1f78e391c1e17aca3f8e550ec21d642b38083238a1d0c723873508ca31ba041c567024a33e4707947f1caa076c2cf81c903a2167469381ad01ee03bc0c589c7139212644e2407f81aa01f472e815519f101f609280d50b3e14d467c86f902a637ea02dce0f00b6095c6c3405b824a016c65b840480b7049403e805b0082010ca5d8d5480fb17a46c38231024a03546fd82bf1aaa054c67c405b824a51fc72a805b0202040c6aa82b71bbd016e0a884a3070620c42d98e39024a167c284885728fe39541b8859d0b42016c64689851946129c068839f0cfa1e4c03e807f010e022433f407f824a51fc72a859d0b3e328c27580d5027e168464681ed198a1f4c23585a50ea101f606a859d0b3e328c09f85a1191a07b46628e6100fa1f4c43f92e3090211fc6108a3b050e32aa03ec59d0b4201f40448d271c8e017622a925a80b705442518383106216cc71c812528fe395402d805d0a86151c7308e47103e525202ec59f0a6a119406a81ed10ae1e54092947f1caa0dc46628e472962372c10180d100fe12942d783a9010619f402e920c810704942cf856d0d6632a203fc371093e0e7202dc15109460e0c41885b31c7203540f681250b3e20d444e88490f2a20eca3f8e5506e233143b587590b3a16846458979027e13ac02d8793074e01ec0b485ad0bfa021472394b1084a372c03f80830ce2349c0df8c8f08aa19b47308541111102160b480d503da0494a3f8e5506e233142178545010a1f4c3a8877f0eea191a02dc12528fe39542d0859f191613ac24f80d5027e25e40f68371198a016c1d087d90c4226043e981bf10e2188c3878cc51c8e153ca5885a51b96189c44449818b3a16842a185471cc2391c40f84228cff19fc723467980be180c1d345b3824a167c06a85350df237ec25181d70ece16849738da705d633e40a9805528ba355424082b729722eca202c2bf1aa90e762ce85a1073e0e743c987d900f61014310842b1c8d054625183831cba20c4092947f1caa035466287590b3e1d9c2ce85a10a2e14ac64589811946329c3818e69195215b47308591103e16cc7238151057a35520a8c7090eea145c0f6885706e204040a884a501a219e43e984670ea139a606a85170b3e14ac65386b30249128e2cf83c7295614cc72e4125894610b4092948d1c4d352e33a92e92429049625181250892349a637c59d0b42326c637853f08a6391a251c4a31c4e352c092d4bf1cc20494734876b0ec21d642d0873d0ce21cc4649847f1965352e6a58cf91a4e128c713812503b6072407b80ef0ed61d6423f8671147951362cf859d09624ab400f85c324d9) (q (ReplayFast.packedGroup 6 0x7c2e184dd09be49b471a8e1724321a9612c8c9a81a303446a38151199a5074352822f1969034608080ff1a72340434980d08d4b366c1ba8ccd006a177491987dd0f321f8445087e31072167ca0e8cb51a9a0f1c29c86d90df2049469b86a49a9b02142cf83830c36366436c83ef0a71351e66680350bba0554308940d01a252846808101280d35062ee941d001a50f2308c4d7097e184269ed43b246534e62cf859d01f2040425b8d009a6f167c2ce86750cee340493280d09a4f18a44178dba99d300fc9194ae5878e0e522f9c101097e35e2202c4cb0d49062e9a5923281a3167c2d08ce8810b17e42fd85f3010a0544068818b080a366c1178ae4880b167c2d083ef077903462fc85fb01a2101426f84c90c23349c09244058bf217ec042815115ca101409286f90a8b4ac40a844058bf217ec20283e51999101606880410bf217ec04281510b5216bc97840d18bf217ec042815115ca16a406a84a30a8a520c4c080431a0204942638e450b5216bc30892f2810b02142fc85fb080a049436d85090ece1d6437d80d115bd02163b385090eb2101437d80d1010910162fc85fb080a349ea3f8d00880b034457285f90bf616a415d82bd0a8a101401f8101280e05546664d198ed61d643384cf9906a331644e864681a317e42fd8cc5024a51fc0688d010976062a662c5f90bf612f426b8cf91a0103462fc85fb28fe340425f84b9087203446d48c9a95cb17e42fd8cc502a22b9421c8c9b1a32340469384b9097612f4068818b1b520492693c5fb0bf232d466281510dc61d9c3ac87031a4d34ce0d285929a4f021456f4d1995ca33e6a4184a299d3374c9738d9095cb33142fc85fb02a232d40ab87670eb21c0c371859f15ca142c56f4cc58bf617e465a85a90b3e33a4a508ccd1982331468081010a6634640c58cf9283a0ad42a24cf987de33e268cc1010992518a680c59f0b42367c9738e30998b33142514ce98bf617e465a8cc5080a33340a98ce90ec21d640e8876725621bf467c86b30656380c54bcae106722a5a67cc5f928fe38c42fd8ccd0ed6076c3ac81c9099213140c580d11b5234643a8c0f70ce21d42674c5fb0b5217cc2cf859d0b424b9c1de926d1b2233541e383ef003e03fc0a9818b255613242588d9e999b167c2d08ce925ce3352662c5f9023222242a2859f256214cc36c8cc5008600d40c583ef19d133161e385a924661f743cc941099831d642cf8767196f1bf429a4cb58b3e16846f592e71b29328ea418d9e9937167c2d0940498df47ac3d44bf5808639125dfc0550c361f9c10d45458b3e16842a24aeb856e359a4e3c0910489261615b84a293031be4958497d8f66211a45dcc8d0af2326a441c03500aa4faa251c0d51a5e128c6a494b1049e34da251c9811ab222ec4c2805b01aa34bc2ee81ff080a10e4680836f110622744be84a31a8a52fc6a88731087612924bec0d51a5e07fc4c0805b0bba10e46808985080a356445d836f110622744408799086619ac30a864712fa1cc46a294bf1aa1260606a8d2f0872340402d8981138e084401a8ccc938f19ac2ee84052875260625189810bd635124cac59d0b42024c21549858c4618946a494b11a6d26061e384a31a8a153e024839487ff16742d0845324b5035602d80d50a9e222420283ff28fe36a46a68d450bb6128c4c2842d08aa35243118980930b222402d80d50a9e0ffc6d48d450946176ca3f8d4d080a16742d0925b1a92188c21b898186e20ad469c82050d021f5c41c887d19990ffe11883fe92fb220c3eb889d1072191c34e837c9177167c2ce86750cee3534a3a8d3887ff016c4448d590bb210142a780d50eb21d9c37e83ff085a115c6a283dd113233321ffcd591a7a1b742ce85a124b635246ac87610eb216742d08d410e7e1ccc6508cc107fe3222444c0d50a9e06942ce8593057e016c2a780d5046222241ee876b0eb219c43b386fd25621d643b386fd0a9e035422b805b073e0fec3358c60913321f49c28e5691131dac3ac867108ae115402d85d729061d9c2d0818b1bd2387c70d866b06e2188c15f86fd1c561b7433a8995193a1f6423e888d0c2901f63b587590b3e1684620867100f9221e1ea83cb1c45153e21c8d010462016c0eb87590ece343c11582eb1a120afc37e8d2b0a9e1b7468c82bf1a56520c68f804b110e2efc16782b31a19221e26384bd1a2e348c2f7886d87de0e522a7cd0f00b6520c68f87590ece1bf469586dd10da13a42a7486da906347c2cf8ca7097a153e9588d228407080c2eb943881ab1d843ac886d293e21b406a82bf0a9e399439a8e128a9f1cc43998e0a81ab21b421c805b0eb21d9c15f82310dfa153c7328df70dba08ac6fb81d70ece0bac6d18bc9059e03522a7c7590ece0afc11886fd00b6221c4448899290622ec4be854f0ad232d24bec05b03a216742d0853f12fa384c70286dd24b632849f7848114a525f602d897d1c9652c41288dce92fb1b742618cb4917737946f888bb0a7e37b245dd4b104a236ba44cc1c904621d641b482bf0b3a330461494830a9e22646ff84c3195d22662ce82f715d522260e482310eb20da415f859d11122d446608c29067a22646f24889839208c43ac8369111237941288daf296237b429f94831be122262b7888891331b7470948898b3a2c845ab82f72769221e0e481d10b3a) (ReplayFast.packedGroup 6 0x367c2ee80d1050e36ac33a82d91b320f2c25c92f085b336aca418d9f0ec21d642ce83ff297e36746d1873d29790a1e00880d5024a36840b4c9810465004608e80d1002236641e584b90bb60e0c4198799024a36841ce92b0802305a46cf8547023a034466a8033050e36742eb8010850f335408c81db03920744a5383ff1b4606a468480f7030e52a2008c05706da02142cf859d0b4211944bc8c8b191a231c24f8847107e0044204888082d304740928da101a2075c2cf87670b3a16841bc849724ca0bb4a3f92ad096233042e4802505de10ac6ce846519162ecc361814305b213ba092c0d107aa04941438d99080e04740b48cd4880f167c2d0843909463424a4183ff1b3e3674274846518810a1e06883d5010a176c25c840701aa128c6af81ff19460db427484bb070620c43ca8857050e1f6433a86811b560adc6c844078972176c09280d107aa167c08e8383106e22842038d9f09d2312a203c59f0b3a101a2a3c59f0b3a040407f8d9f28ea364225cc041008603546af440786f24994a3f8d91108636aa092c12501a20e6428483f0824b049468485a31b4608b66d494be824b10e408e822d1b3a03442cf812528fe367c68c84e90cd63292092c0d10a121d643b385a10df604942328c90845b03442848399045a529c1f8422d8b46368a092cdab0db6368208ec22d28fe04942ee80d10b3e047426a84c90806393208ec22d28fe049401f85dd023a034470f84bf1c4648cca2287dd0f32177404283d10c3508b6092803f023a0344042859f0b3a16842038e2b0996387c25892ad01f2009433985c90856386c1168ce4880f04942ee80d10b3e137c26a8e5f080751dc9ad422d8bba07fc1b6805724661f6c3ca87930fb2101c4634125823a04941168d7309be362a116c4030972137c1168daa897308b46cc4403880638ac26b8cc11c45100e26f84d51982397a092c403023a0344a3f8e1f1afa367c2ed804109aa39341168df1024a33c2201c11d01a2132425f8e230732167c1fa8532824b4ac40a986d923fd047608e85bb0bd617bc95681251b16132c6be4125823a16ec95685eb0bfa52fc09284cb04b234aa092c2591a3d047608c80d103b607242d081250806485ca5391c71a3203dc2a3811d1a0a12e46bd454799a2151612c8cc8823b015c1ec836d0bba04749f49448823b17740ff808502aa047491987db0fba1e4c3cc861b0db24ac472080811a45100e2a285470bfa100c2628d7d19e2177401a83d900ae184403a8153130237c2201c5450bfa360467a85dd07b2100c308c7b3112e29ca201c981080517f62fe8e65099639422fec4dd098a39622a3c59f0b3a1684a3f84b1255a00942e4842b0bfa13746c58cfd0a8e392a2fecd8119ea390c2a3c465288e231c42287e28a8b1514a3f85471cca135c72d454789ba134472f45458a8a13442628e4c8a8b394425f8e5a824b049468c947f03b607241158cd51b3e13143358da31b5203dc2fe8d08880737dc67a80331c6d049606881250a8a135c2018da31cb608b46604403809e0e540688399242e529c1fc8cc1045a076c0e480f719aa34246ce80d101de1dac3ac86710b42100a2a2c76b03b61d640e485a119fa399490b94a71a5603dc72585438ce212e6077840388ca19ac51a41258eb2167c3b384dd09a236ac72f822d196d03462eb81251b36034411584b882d30554559412581a212e406a8ccd0b3e1684a268d0106e2100c09285ed0a861514009804f077e05a41e385468a8b034425c80d5080604942f68543289a34041b88ccd0a8a05a41f28547916a20cc3cc8547256233341f280850db24a4a2a3cccd02a205541fd8ab28a8b33343b58759072a0fbc0a881552945150ea268d010c2213240a8854702d1100ea268d0101a212e406a84cb289a34041b884030db21b6c2a2440386ea34dc34b85a10b3e4b9c06884b9199a02143ac876708061bec2a1861b112a20e445a81690d4b17bc2a3c04f10d9150e2cf85468807333404284030c360f1c1f692cd02a1100e2d08c910b3a32b44c58ccd010a223444a88930fb220e44508403116a1a7c6ce81690ada529c6d144b98b3e16842a140d181a2128c25c94831a0112e606884391936333401a85dd03fe02141b884b9024a19d43528d9b11321f6438248998c4226546938e2e8d4b167c2d092e70972049433a837101a210e464d85dd03fe021435287d9111a2262352c6210c4626546ce44b986e2034425c84a30872326c022859f0b4232540b485eb07fe485c1ca8d190d4a4b9c1f78da30b460542352c59d0d4a38bc29f866b1955325606884b9199a22d44198799113333342ee80851cad05a62cf85a102d112e621c8c9b0946177466680850b3e16742d094831a0212e49738c951c2e0f9426088991c69325621c8c9b0946520c68085a10b3e177425c92e71a8e0dc466681ff010a0dec1ff86a51c5e346429f8623192a395c24d938a9a8f049426184c71c6a52fc70b44b98946520c6808d9b0972049425e84c702a2366469cc3ef074112e625194831a0210e464d8045199a02142ce84b91b320f942608da3113306942c9842d113112e66cd85eb242e0e546d183ef09720542068c59f0b42351c0a880d11a72340426584c9098a049435292e71b320fbc2f5946f077d1a9670b8e351b521a9269cc59f0b3a51fc25892ad024a))) (q (ReplayFast.packedGroup 6 0xe026acc8b10dd1355604c82449aa709d41214d4b8996352a154c5cf055133f63668cfc999b1dcc6664d5183ce4f726a6c7752735351e39293a6918f079c46344038ade100a69bc58f291d34ae2fd8e2c94e7175c5394d27869a50aa640c52b190115c62b892d2932b05244ca4d25867a4c1a01dc04300751a4636686909a3f0cec9f04d1b841e51aa4cbc58b132d34660f2931c9a27162498948bd8b164cea45ac72311790dae1b588b49a1b1e0c1ad488982322222685c59d23c1189e2ed86269a13012422992fe9a0315442144cfd8ba2173c8f2802d07661412673c56926fd338620a80e108e5335636a939c999b147c96342d78d7e0b5a50acc97142933260b9856099471c746514cb780ce0efa656d28d1e0a0f2477f4ca382e612a42c58560993718ac2154c97891e123423e8a34992b162c25a4c418c0a0f02575c06303b92886242848f08fa2882522c48f091a12145144995844a0baa4c5c98b18a6148455e498b8a3a14a4570498183ea036c0ee49799302262c4bc83d11e01262e4c5898187be26024c5c9791df526161e9908093030fac1e9918e92f30f741e48f0691ff168406e81dc91fb07ac0ad48c78ade169a44cc8fd11fe174a443c6d923b214ac56141858a2a0612436cb1d08fe2c62421c633013a163c2c68428907f195c2e9483783ce1e0c9bd47618d121ae2382c09b0aaa10a2308c091048d17f63ab875f0e79151e3c286fa8a7f16749cb44e98e360a6c19581cb05c913360fb83688807059420144b9946211fc522449f83ce0642201c1e703250ffe0f29346830b1dec9c14125896216eca18411d8bde4ad2041c5d90dba504a03ec677052d002606881c903a2002403e81250106348c21c8119023a06140d484391cb6061c3b587590b422cfc338847f168d06163b587590b42529c0c28e408107049403e947f01a21dac3ac85a10b46020c68f8e510872529c08e8e3f030b19c4232866b191d020e2d180d1024a01f42748185023210e46928d19294e346c0419490830b034400483d509d20e642cf84a3023a0fe4625412580fa51fc09280d11b5206121f8c5eb1a6106161ff876b0eb2167c2d086710b463944721866b08ca13a464b412580fa36a41ff947f001203442ce85a11c82396c726853f1a3219ac2328c9880fb0024068836d010a16742d08887024a176c0c2843901aa128ca4183f100fa348c6bf8e4d1bb207fc021868108061f644188381081310b421b925b1c81100e3108623132a390203ec3f1030a128ca4180d5087204942ed800901a2221c03e8d0d1a3e3414a438681020613a4021922680fb0fc40c284a329060024068812507320fdc06a849f01a2221c1b6807d1ace35f420484e90d02040c25d921c80fb128c2ed8043080620c441d883310ae1ecc3cc940300fa51246788cd909d24fea03ec50f00f9100e2ce8381070610b46998402893f176c068888706da14aca018895107210240218521070510266688d7d097622d2201c4bb099a39421f8c18513090a1e2b78a3a830b049408e800901a2221c2ed8041070620cc3cc883b0f6620c41cc859f07ee0614143851718950a1e3ca80410bb600240688d6519e5061600480d107320fdc08e888715650496092947f1c3d049609280d10012388c274811d110e167c62580d107320fc2092c0091c46034406a84a31ae6520c70f84e90bba388c06888870732167c67283f7006a312c290851f23fd004601f8d528013049400881851ae6034414380091c3652c41278db6850f1774539943f112d0616068876b0eb216840c283d900ae0a1c08e80330bae19c4539866b112a323c3d8848100e50a1e21c81850022175c0688a73111a225c3ca87e5118e11941438d051a3652c41278d0a850f175c1ff8d7b006a48ca0c2c5eb28fe03442ce85a119e2061421c8cc9242e0ffc68c8cf519da19ac232853f19310616068811d1a3219ac0ed81c90b42323c232848119da28f41ff80f6802308ac0084125850e100c09280d10796176c24f80d5023a01040808409070620ec3df8ce1030a332224fc403024a127c06883cb0bb604740208101070620ec3df87e5246635bc0c28d04893f10e468282571a25102601b80d10796176c08e94611c6d0b662e08242850f0494143898104b2343a143c12501a20f2c2ed82d91a0a035408e8041050d0b660688439023a0b620c2c18502590b661e580850bb610e401c82d888070494a3f80111a3e102421c803901a20f2c2ed811d070620ec3d980391c6e33c2092c0d10796176ca3f8011024a100c08e8041070620ec3f2822b246635f2204c22f1be1100e2ed859f01aa128ca4184031af90a1e1c188330f320214143439d8ef64f3a0b4cc8f090228f2092c011045603441e585db024a05a425180410739101e0488269048105a61e585db0812101c0b444098796176c1cec39d0705101e225837d073b339c41942d9870620cc3cc8287a88a186a092c0d1023a1304251812502d316740218d81256206943598594824b13041e585db06da02140b48287024a1f640ff820515d504962ed8681056e04946b342878b3a1f6c4189233070236042168d3282d3176c3108623132a35ec092d44526b5004600880d5024a368425184391a12520c6cf828702d236ac26384c31b3252fc6d14287824a368400884a30872342406a8d5f2906) (q (ReplayFast.packedGroup 6 0xbc45c84c9da9aa3272a7cc50929f14c1e57882f1179139563028e54a50b057c98351938d3a147c2bc92ae889f4a142279192a7534ea4656550589022ffaa81c8b90dd5540602f821ca4771dcc295923aa9ff433c2e954fd8d5e0b22a7dc7bf112d53e63778c5697a31c245e854f7826a0b02a7aca0d090e280aa79c115096953c69d78a21142551ae14d946b0655509e2498489182527c64f8942705ee0bd44f249f1941e26d417889f0a9df0ee403554ed88fa28e2a75c3af00d553a60e182ea94af296c1798a56a9cf2a3c1798a80a8631234a184dab82e236ac19554e5890e2ff2a71c76d0ed6043472854bb813252eaa70c53b23f9171e2e385cd0cc1537e3be835ca81b0dd4a064cb9997214ac28a8ae2a9bb13d41fa54db8c0a0f12a6cc3ab0a6950361bb940d29af037423954d5890e11fc63654d381b601aaa68c6032359533e54582f31551334e5e28cd2a99b178ca1e54cba29644f48a28ee30bc2371621b8dc4a993015c02a90c8a98f531c1f583d11e09531e78a83d3235953166038c6105ee2ae2a61c1f303ce07b452d54c1932a4f52a5fd4bf07c20fb477554bfa2ce0f8c77b54bda306458c1f28ef2a97718b412454b98ade15ec62653eb8efe4faaa5bc6050779528e2db94a2a96b008400e8013044a478c03554b18246308aa56c06918811bbe9bd86eea95723cc4848957073a254270fce1f295311fc2438c0ca94716e43304bf382ca058c5f9549f8bc2369a9ebc76d0ed61d94035850706f24f5aa06c5c52819521e3b6875f0ed61d5ca4354958c56109aa49c08f011a0772a48c0490179523e009801501d152363168244a91702640ee54878c1608a2a40c4c906d551de0cc80c495b3145456c546f85364a9ca35c1cb05d1518e009801d018951861f28e80a8bb01140628025026950e617a9438a8b30bdc295857f1a190646292877d05ee0642a1fc1230b0e1dd429093ea9a9b1c2c19c8d4c91470bdc29288a2a48b15bc0b292109aa316049228d50a6fb18b412145858c5a4df20c8c33d024616140c8486790ce20aaa1cc77303c21494091869d240d50c623f8ab0a10f04f4843542b808e4812a0ec6af11631d7c3ab873e90134bd40db87c48f9b0a8c6d047c582461f3216bc2d71012201443d87c5116223140ad84dd0dd1504e2e185c90cc106460f0819106b9228e09181eb0682161c4518191904e20ac3e187cb0321481e09e86bf240d35561948d55065550460bc82449c7338e43e7540d8b961982666c1ed1999501e0b8829b06555016104820d05cd500e31689c6a7d707842d3887910ee1f0c3e481918322056a9f4c76d0ed6066c09993e303b94e8668f833b02c64e8241fc65b107d4f86151832aa7bb1dcc34e86e8a74f1db43b591f302694e7689e844d1f094e2e180821f27154e6e10f83091c8d4e5e0228134a7170a7c173537f8eae1d9418786ad0df91406281850102960f029bdc37906ea14029adc20d06f21a4c2e9534b833a03129a3c29f05d14cee1798db2a5eb14840f6812325ea4b1298ec71302d615323a5d081079a41ea377d1e50a091bae377874b0dd54c4e07481dca60f125c2b251f78a0a47dc2805301812a0912979c1630f92127a978c8170fa14b4e969847b090a2ac2969caaf08fa2afa966c70b06354b1e09181949b9f0c3c6e752b5860249b2956c1730b16158a946c58d2635275e23d89d6a40f481c3744b71890212245b8526d8536488a932c14d05d9498e0a184eea4b70c1c37e5245a4a2169a913c13f19492d262908b4892fb015ca05897d00e548763ba85790b4d2f1617b82f1178923fe0fa88fea42b16041a08d0ca41b0c0416551f7828e12d28f0c29b254d41c6055857f20e147660e582eca31f04f416b508785160b5a838c1e71e5b0cdc980455d8ac615740bb92a0993b327423d8c849d4f1af42784e83827a056a71dc3371c7539a697383f49ccb0f941ec90709cc317e49a64e5d8a2e32926e3c0571b8e51e272dd1f3029d396619081dc9caf14a42958c089cab0eac3304e5182220772727c7350e664562725c17d02ea12d2723c14d05d539163018e829c8707941a088a290d721ac4124e41821e12d20cac1950366065a6e4c75f0eae372271dc1630f9906460db81909c73201c16b4cb995da145c65c4e37955e2ff417b8c3a9c6b301c5d282f1157138c622b83909c5f18fc3208c3c9c5b162439e4e2b9c560fa41ed8ea29c573aac1ef90769c4f37ec57685211961387e609847b1835385e55585211849384e0be832e9c1f498c03c4e0580aa369a701c5fb0b6a1f9e3f38618946b28d423d8a289bff120460d4bc1827e04f45e04dfb8a56147c56e4ded8d7e33326f2cf091e360f2c7814c818a5214ac6304c7d990231f26efc7a900e50e76295839c9bb712d42834dd98df217c2567c013159d374e21b8ea69b9f1d5c3b286b50df9372e0198ea29a1b4b8c9228d0c9b8f222c0394dc580ae369a6e0c025017936ee10f82ea9b6f1be429d4db38d7e1bb26d7cdaf20f210ec8394daf886e112c8434dab855e069a6d3c03700e6368e931887c9b4305c41954d9f88aa49326cec8390c4d366e13a86609b3302440604d95900a35626c8c32d133205e40624d87806e0f946bcc0550b6a31bc0394d6f83ea069a6b2c5fb07ba1864446889523d620e48fb83809ac70f749384d5f9e5a) (ReplayFast.packedGroup 6 0x3bdc85f916700aa527aa20c0372882189a235c46b2a711baea618b1115fe395c3bc85a710f222cc33586eaaa5f065c079827d050a195c1d5847308a62eea82ad0d9049e4152a8fc5e1006e21f4a4f883b00ae01543f29233206d5436aa08aeca97b085435b85f0a9634fa458a8337179552a63af87570e7e3724357883e832f54cc0cb54338ade31ca9f4c33d06622c22903c75f01ee3cac06c948d06593fae0b18d60889f081c109802c832f0a1413e940d050a09f40cb81cd038a074c06e80f30b8e113c8ea81a702624fa2227c197050a0374140844f1c3d395e61594b12a5d113e0cb827d050a0374a5181cd01b2036c079844f0ebe504ca4a954b226e395c2c994db0aca50cc1f94e57832e07340e980d901ba03cc3af827d291a0cb414285c70eca552c28191370ace164c72b8feb09564f8c109954911f252f289bc75f0eae1d0a7f5c197039a03643af827d291a0cb42438e57850a550c713953a9c2f121c23d8b40972f0bd45cb444f84fa0a14a519495050231042278e572a7e14eca63444f8ebe1d9429d8c7d071e32b4a9e85670ac6113ca5c8b2297e3096482e4a5787ba0f4489b488785ea481a1ffca5707fd128663a857b1671065e250875f0eae1cfc3a1819703ea221c07b4a6b997a2fdc9e08b8892af4f1c11b88ef90361fe49a7488783ea0a1413e876d0ed636a405a80af033a077444385c723ca14d41f9806729b5221e32b8bba832f1d7c3ab873f0d5e37243a184a1050a09f414085932a1a065c44348b99c2e14aca8f4887910e255c615883f2951221e9be88871c3e118c41f95452a420064015820d11e6253c4998535026a3faa443c947107e387a0cbc27d050a1d7c3ab873f0e86164ca86856705021d94a61888717e22c44aa8882b14d61f2c0cb80ab18ee14845644887aa96553413e875f0eae1cfc6e487430b26543435784a111720a146fd827d26fa1d94a888f2b11de171c2438887219e140c28280c709560ecc04f802d042623e4aa4c33d17c319ac496cf9504b241b247ccb330a42297a477c765107e497c8ee852b11f122e6142827d2a96553414084a12a221d5c3af87430ace1cfc6e485932a1a530caa488b9090e52f495d833308fe2f8245cc77d0d5e1d9432b883f24be526c4778361117224b2aa5c27d050a1d7c3ab873f0a121d0c2c9950d0ace5524aa7954aaa8b1d9432b883f0756544401384731a02141aa86c76527a254340be92a7291a0ac415a801d2a8955363af87570e7e1d0c2c9856709420a1413e94031b524f44aa683faaaa32c4495d554d8a125524aa6954f867a4aeaaa6c5092a97121ca5ed4bd1615540e3be950306c15526aa192baaa8f0cdc5e65545a90e08caaa1c33d06622c3a52bc2f714ad550617982f71515251e00c80270189128663e8947050a0a043af8757094255042b38742aa8354fc3b280f703ea54f60f9878325764b8c43f882d2a7a2fc2a9fcbfd090e301aa5ec331257512863af87570e86251c142827d0942528c29d838f2a26096ca5e54b7846e4d3a250c947050a0a048b684a129c945b60fa80f6894312846e4838e8943251c140827d0a76530c32b85670eca544445886b70d5e54a4a4d883f297a2c4447784a09b8b32b48c18ef322ea458c8b685d71b894b4e3b286050a0252da4a3c28504fa0a043b6875f0ed61d5c07a9403128e528c2e3920b0a7631f496980b5015e4d543a18567033a07748f294b72752387c0f992bb0f064b8c43f882d06c20cc454882f717b94b4ea51920b2806518c70f8c4112f21d7c3ab8743298631f42b3859327a24b4c588877d0b4e21fc416953d86c20bdc19e8a5ca5a74aec64e852b25a5251e14282810ebe1d5c45886b70d5e20fc63e8019004e03143a185672a7a251c2468952aa7b07cc104820704660bbc0de84a18efa1282a9dc567257554e6a618bf10efa0d7a720c76d0ed63902809d01f098e404aa58caa929622c72579c1650ade127a4b2c5e91c090d661ac8823102a4aeca9c848d15e615bc4b25539921a15bc4c855378f020d825a4c47f18612a1e17982f7150d29ae5a48a6a97472e9423f8ba2aa6b042409a55338eae1d941879518aa6308241038232aa5f2c745e98e3b184554b61ef90f8aa5754ac246847f17fd54ae603847d183554a6a089527041a20faa93c2a32821547e28f8aa4a9cb547c24694e4aa4b02e4a91c58f1e564fbaa90c909107e2c6272bd5211cae2aaaa90c52b1552123454f551f98261214603551d83c24d8a477c2f705e623baa8dc1551fdd546635986fc994f329c28b8adea7071acc37f4e55882211ca57fc77d06c2209c41588b310f61ba497186bf15fd2eee1fa83fb1caa14d2580c52b0a3e2b62496c6970d5e1ba49c1883f0d7e24b257fcaff118e4b145dd4aff95fe15a45805517a80a526c0e181d301ee545605880b723c5526e1809405293550469689411254d544e7da83eb1d0154460e1950f83a603daa86c30128dd2fc6a618bf105de5434a378b1117d554361ff833d17d52fc61ac83610f022fc2a85c2e9038603da579cb2916124f1c5794a678a562aba52aca6714b24f1c52a5509a9b20feaa83c52b14b92fc619e8b5288632fc421f843122bd2fc68bb842f22c92c161ba837307e52a6e3af817529c60cba1ffcb0505e229aa0cbc3ff032e2a6c0918bf097e72fcc0c954d59536))))) (q (q (q (ReplayFast.packedGroup 6 0x159c1408a550ebe1d9433085c7040e08c41d283f905d622e471386050a7e0cb4235825b04a654e4411881506b24a0c53581571d150d661ac925f08fe29dc54a93c715a129ae0ac928288d7530c235928714d63a12235c8b908d62c44128833129ce3d82235c8b9298654e441588230f96205423545c78cc2065c001808304fa0a140ff80c7070e03ac2e34a8985e62a222e3cb05078e29541fc86051c4e171c5f9825904a619ac8254bf39882093c5f98e70988319ac7a54bf39d86093c7a748f380aa383a330c1970006020c13e828503fe031c1c38f2b2a222c142c7828114aa1d7c3b28661040e08c41d283f905d6181429f832d17e6310412990df1fc643fc0a988f298833ed47c2928711e719aca868e568cc3065c001808304fa0a140ff80c7070e03ac58283c707f2181475d85c7841614fe31682432a4e174a063c3f3018e11720ffc00314aa31f40ff822b0c0e08bc0cb8589050a09f4041800301d614fc1b984512a2231042e394d70cc218b45f98ec51c82096402b8fa28b8f1d940349319290e140c9a38e7a8a7f07fc0418197000652f42e38cad0a7d161612793228a7f08ac29f822f050a09f421680eb0eca503422e862b0b0a545c5f9948700a239046d390768b8f171ca5641ff832e0a1413e8083000629540ff821504260e5463e842d01d61174063858512f22fcc4798f9b04a643d20ffc00314aa31f4142827d0106065c00180eb281a07fc6208ebb291a00546e483949d772fcc75d8ec59e8e094c8234ebb9d863aea5f9cbf31d013b0e02a8e409d77428c1268f5a9d6701542ee8e0e9883531ca89860504a63104105862d29521982620c259208d07fe21680eb08ba031c2c2897903fd14fe2f185d7212907fe0ff853f17e7094c76340c78c0a171c063427584ea523252ac7570eca0c3c9c1446b94aa2fcc201851f15b50d668ee8ad915bd020e0cb80b7016202e4001842d01d61d94140827d050a03cc07a9403281a0d647598083041208aca609487274e014403483f90dde53e423593a918813ace3ab87652705020e0758197000602e4140827d050a03cc07a940d06b2020a720c5e31c1f00d491b92329b8b11b40634c419d663104a4f901102a644f2620cc410bc6178483b4c419d663aec375c87d006e383a041d403085a08cc89b83a50b12115c22a83fb18fa1baca098c41298e532c04182b51b8a4b449f482511cae19ac87f4083a98e0fec72088f3202246348d191a10066020a720cf151e2e1b7427948f3a992527a375c20729510d66a01842d061e0c041178231226e162422b94bd07f631f47618359282631021acc605226e115c1fd8c7d0b120bbc050875f0eae1d9432b95290e7e5074a5486971c8200841ac83c31622140c37581371cae253c47989090ef24bd2761d4c71d66547c75dd0f5049e41da759cec7049e3aaa620cc4125a6007c25a4359a9860d64a554e7ba56653cc1604bbb8082137c9394003aa66000a54dc69329e5171e236845c8b6700fc74844a58bc648ca235c453072a11cca5143a58ebe1d5c2d941ffaa3e07fc1298259208107fe7b2824f1e7d000e0cb853b0006544413e8285281a14d427383c7050210b439480eb0eca07fc1c4838707de141c25281c501b2036c06e9207291a171c9f184ab0216045464d845f0b1e530c23594c1290e39ec1d2446b845e08c48e3846a894b3cac13e82850502065c075876501ee077c0fa88bf094a2eec239845f1536504c2c494f3096a542c953801f26fa521c73dcf071cf629ac1298ebb1d663b1475e82cf0cd611945da4a6b94d639d273dce7b04a63b0a783cf0d1e0e502a786cf0d04a629ac86d4f0d9efe29ae3358e572a8229aa5ddc397226d2a6e142827d01d61d94239845f2826162425a94f3004a007ca85948d290e0e961d28ec904a63a121d2cbbb00ae2a6c01880730f521e5491c83a508ca433254dcf311eee3e247ae8a9b1f592eee87d82531f492a6e0a982cf08ca2a22252c42d0e5208bc1189137238e16242288473282612d4012948d08d711ac25285598a7e09641298e9c8a7f39c41278e6c894b25f429f825923e240dc02a84a48a7f3d9c1278f4088d714fc2358ec91d5e0934742453fa10243ec1268fa488d7015c54d41ff977618ac22e400384fa0a140cb853b281a14d414080eb017202c407980f5016e54bc3b6876b0a6a171c8f281dd28264e9ca0180a109ce14ec1e3842d0e521d7c3b2846b27ae141c1fa822f0c0e08ac72084ab0ab2115ca6086610a7a4ca4155802d0c4201440ff80030a7e17e41d48f078f2a2234539453f9d86093c75240038a7e25f4a058003006a00cc4208fc7109a103a29fc4a5006a00cc7e244a58bae01cc3d6889d094907fe29f8f071d923b5c74b8f0d1d5e0db40ff453f8a7e2a6c01a80331f9d2a6e03987a90f561e543ee83a9074a16a49198465211114fe8409149299a40620ffc08b081e07fc07f803f271111ae3b6876b0a6a171c8f281dd02be4e9c29d83c70a1210b430283b307de031c01684591536538c29f856708d543e62f0926695ff41ec12790f888d7171c3af87570eca1cfc34b846b058253041158aff257654ea57fd4a32826530c58886eb1cae1de42d388770f9211fc60c8aa326c65482375d4c315fe0cf41ff446b8ebe1d5c39f86970eca0bbc180822f0dd611aca9dce570cd6) (q (ReplayFast.packedGroup 6 0x80473d554d88ca21ca044c59f0b42015402b80889c17016c1f58cf49a53095c7054a6b8bce34a453544a78cea129aa94c58103ce4aba981c1e7260505ee0bd9528aa970ad419553658ea64d92a89c53b0a6a0eaca895549a4462a6c909554587de54baa93c4712a4e1fbaa89d51308ed55061d583f4918705f499784b3118554fe0be88c38e4a0caa1afc8c3105a0d7a92fc6c90a5e497aa9ec3dd203154ee1fa853aaa7316fc2e886b8aa670a044e0552f8bd60e3aa96c19b02694d1e3ab8755268d54a60bb802caa4f07342378564a6bb4d741ae5521875a196c23b551f86160da2a8bc47108e61d94a89c1d30a0d4e3623884730ebe4e32997c17d265d1c863f284a48e3b1c7439085d2aa1b194c3f7550b81ba11daa7fc04d072953e63b2846d0a0d53ce00c802b026953c602380bca9c70fe41c748518fca511a425c8511095533632385ad0cd9532e32994bd8f1619c2a56c01f026952ae04980c0a953007c95053af81de4ebaa51c5d719d1521e04680930fdd215603987b310a950de1b9838729fd214e4298890a83b1a0414b540d8dc60fb430f53e98c46103a9d7c03100e516c62fd8055106216c48f593a29c7303f407d80ff1c7130c6a7893af090230c29edd37d27af36243f7438d813a0e329e2c06927894f0636486fca393006401380c09ccb4724114474ba78239943a553c58c1a0f029e0ceaf1d460f2c75252fb8d1e1a2c3b752cf8d0a1a0c3b74df583c60d0c05281929be70cfc1af479f826204cc071431ba77a0c6a376c1ef06620d7a33ec32b022e1c9438f84ae8ccf035c96746139bea37cc0ee45418f0607cc1b0882711661af43769329027e4bec30982f70d7a1e0c0f9834708fe199c2758361104e208c3e18865110a23f475393db0cfa150408080570f3d4bee17b92faa753209c4328ea7090251e48fa88728d8b1b1c36285d2a74f1e0c0f8937902b54e6e3c2938b88021bf29c4c78d061a13329c1c6bd0a361bb29b1c6c9268f0eac92f933383a611da97dc15d25f6490a994c13f0d7a1df41b088270f86219445988fd27b6132c3744ea7827e146c753532385124696073865f234947de97d95368e2b1c6438a875d0a5e151c35891f70762493a97fc3ab27954b4e17b92428a9319341a688271056208c4328d27110a1524277407989fe019c1e1407780f2000403b527d8b82172493e528d826602ec0d7527d896a007c1e052738c121dba917c5ef0729483e1048278a34b11d494a8278a33707bc1af4fe1849e3f824fcc03f2466483c09349dba34a13148cd48e58d0e12ba414cfeb2351205e38581b290131a2415547f784a241b2383c04d072106d638c81b5149649cc50587530eba0c44a8c41b58e3249cc5058283036a1c649398a0b14921de44d88a3b0e321c6c4fc93b913920cdc40441b58e3226c438c9273141606d417789db0e3627e43a9870727720da43a289c9046e0cdc0ef856702c60c7c295922f21e906d6177871911ca1c5c3a9875d06d2070c4d882f513da1adca4d41b3866208dc3c0864b036609940da81b9278906ce3fb87f5102e208c18f81b3105149ce1ab875f0ea6499e3388288825f002402d4129825e0014094485b90b635bc2cd52378efe1dd46164a578af615a45a743c994ae45041e4914880e300cc03846078c5a181a67fc1a519fd481e3679346a3e31b3c9c551ed8d964e6a8c7c2f5231d354e3168d528f9b1c7c3e651dd8e324a32723c6d51c8d1a460a38690932f1c844cb51bd86ea47b209cc13d027146ee62d856f165546be22484331f01329e6538c849f33110422484331f3144e622084491ef943ee12c903ca1eb1dec2d350dd8c8e48a41be50cd886644e2653c52b158d2b668ee8ca70a562b62846c45525fd42068469080a14718ac211508d84b6094412b8f36a1033b1479e824f1ec53b1612c8ec4a0fb1234242847d18d541d623f8c910a562b3280fc3ab19a912ee46490c309aa12ec8114c21963615bc61050198bd2010c9995011981e0cf45994feba37a1324817441d883a164a568cfeb15a23f427f5c4c709be3f227e2c51f15a9397672e8add0a162b8a72ec5211cb9366e14d92d08c0f181c6cd4fa5a0ba093c8714fa38c46189486e4f658a3e4b7a7adc5dd07b2015c7074ec584a6096c81f45858b0a3b127a7c44908663ea2786cee307d6454a783c6b30a753bf6a188ab89d930f941e691ae96932d2461c4ebb811650da25fc4bf09a246ea25ec4d7099e12f480f4e9383f24a8a73dc05f24f939c68468fcd0996426a72bcc7508fe319a720c10109924aaa6e4c2cb2a6a0b0a622c73f1b521d0a620c4c900212fce01b927296232c447488e93098e3a62588cb1109be13247884b119e06132c77e4ad18992424254ac6770d4d29de220949e94d719d43534a67a0ea3f0c265907c94ab313c23f8c3e91732a7c5488a7527822ada330ca9f0a4230022e3c75f0eae1cfc6e486af259514fe1998fea88d712142468974874b195c92394d686b311ec62241ff94ce30ea0cbd01507be3a5a063c0c71d820f7476440c787d654b2041c0831dee0f74775408387d60f7c8b340038ebe1d5c3a1828504fa020c0cb80030eca07fc5828f2b018e0e241c3845106b20824117860707f214fc034948727aa036404f4359832e000c041827d050a07fc06383871e56544458285890b1e) (ReplayFast.packedGroup 6 0xdc11594c9108a1fb449390d110e64322422c845107221f431385a9289e46b2493d1e729a24e8a253c37506ee3c1478584a720323aac1158f151d7217e402f821d0fda2114aa644a786ee10bc7854023819a2c141bb892b12d2008c7718f0b094e3aac2179018894f2c141b9837904563ae41678ed305660ad4588896080472c1449584a7019a25a401180290b8a006c493842d046608a413e8269018216124b4c2ef061e0c2c4b488db11ea1afc0f5877d027a0d8441387c3116623f437484df12c1249e01b83752032425483f88738bb6505c313485781825572253cb05094e259c32084a706ea08aca6480cd2b62527a2a4c5b10c4d129e5828231019a0dd43318283050a236c46e84a711ea0bc48a991450bb6189c9c29478894f00a400d8377085a029c0608fa8819b0dcc77f8375231a015c1bc91971c422c14493913d04620c04187830b045e41dc495896911b623d48d090c5006a04f435f877d03d63d6c10883610fb6209c3ca91eb10ae1f0c4598873281616d447e86e9019a15249948e39094d249e582892711b60a0c140896709262372493c2ef160a25b417882f71256249c4b4496d960a23d2493c6cb2b06249c4b6863f12cd56c658295ad8926259a7d4c4371f51368e6d18074aa03180ca805361a05213248db4955857e06ba4a6c75d0e7d12ee28484ba91b74d844aa95af129a120414288daa6c34d841ba837708fe56b29b0c49311b515c62c081e70eea142c2b893610b4d56be1ba83772b4556b6a6b894cab5707041b455a983ee4a8a9bdc6c926f5127614d82c28283050424e84eeab4f072c0e181aaa37346e4264902aab4b4114877824f20d5411612b9044ab47194c238498d8a56145cad1898d0d92260aad1c5090a2e4dec4c155a185361faaacfc50909d5567613f8244ab3705b409881aaab334cdc38381a8ab2f07dc0d5480b83da48ec405918e984b0cd48c9451d8a4e14746125595860649b218dc70b0635564e37a8790ab231ad4380530382c615fc19b80ab2605563e2bd9302968b15ac2bf85771689563604d842a82bb14ac09e82f502b94c4ea499312ab17124c4e45589867a273a72cc2dd1cb1561e5a38c23242a32caac2c7530d29560e3c287029c4b38947e55073888210cc8395581822a484aabfc687096955f63b287570e05107e070841eaaf7178c2f085d720f51aae35586b10ba555e684a86dd212d35c63c68d70aaef1d5428155758a5634329afc78926bd55ce12282412ae318c4195519588824652977c44908823e7a353d2ef0d4d46562199194aadf1b24281556d8ec20b02ab5c041070155a606e80d9084d55961ba83b1028e55924ebcb7113ad559e33b82989acb176c6b255658a0612b42e95563807a55862ed85fb1abd557e82e86db20bd557621784431f512a966f38aa4883f107c3f74bf58bd22fd2aadc48115a5556632994da801f0e44007838eaaaf0374a8655558b1e118214bc677052d499636a926490e30f944388626aaa7154454d54a58756542a6aec0551ab95266306822f244608a2a45c88b0c3551ee31785530851517e04e86330489507697d84b4a7ef1a1c9f9c5510969064e0b1833b03254f6e12080e127b54d5e1789356a7c306ac6d481a694d7179c01f84c3020229ac2c080109c1308c41624dc388ae4be25ccc2f7173134866908dc304a23822690ce09282a096c69053a98b9212d29a8c59f26a14de634682aaa41f02ac6b0431982c60c62879c67502024fda72dc0dd26120eaca8883f308a6535a728ccd315d938a6a5294989c4b389426e84d1212d389684d84d72125217e0e5832a89cb169c272885f10ed38763bb81650aea358270cc71f27c1382e38d92749c030eaca6b4df784a643ca6f3cde7050226b26f3c28309262b726e8c58f0e8936d612080952915360617f8e469aeb1acc3804d71860e1b2c3814d43953636c2694c1eb26f13456081941c99c7396c0ee4be98eba141a3dbc443007a0e043db80ac97330bd45cc869d173d2e4612d8f3a96c30cfc1988be896b711242208f9a96b319043228cc294e3082c90749278f160c2438147ff86a6051472887eb8d960ba23cbc29d05c90c569ac81a6852b013c2f7839285271e5c10d4291852235c46ba829104b235c2148c85916b237441188e2519c6379c2fd8055059e08743f587ff05220a4c14a80ff0cee350c15f8e2885230a44a0a8db516b2374418a8e008523216471285fb16b237441188de7059e338c02a821d0fda29c41008d1528f6517c49382910f420dbc70c82371b5a36d2148c8591c4a2d646e882311bce338c14880ff1a860afc71486dd0bb20fac14b49279a2a517ca3d88591c4a17ec5ac8dd10462379c1678ce300aa08743f6820106a21d6c1a98769124e1e8407f8d43057e38a437e86dd17212d665ac82311bcd29c6118885906a60d541a78de714e22d646e882cf16b60cc47004b5990b20d441a98d8f068a0ad41598e1d28be38a46a183710202132c01c8ce3040201540a993f294e3379c1a8835306aa0d3c5ac8b6105e229c20c2c52b091e209c45988650f860bdc249877b1d4e04fc9c1818502ba176402b93a899eb2ccc2c08c78852f17ec167861b111a47ac3fd821d001a0a5a044ccf51a52360406a80330112016c0428e0b046237dc0a9955180ea553e3d988970cd948be027922e9cf7))) (q (ReplayFast.packedGroup 6 0x1c2c0d9890d123a4202197c2d30b9a240c46a82d504161434499823702c64f7c877881d10361f2c3fc8df50c7e23644a988d1065d143616985cd12060b54103820b1a3220ac41187cb0fea20549ef850d04a642041278195128e41ac22b893b20c2135495d48d1840e082c00c9557211a4202286c2d30b9a0b5410590ef269e24e41698903040e009c10580190c7e42044a080bd211a555a197d34f12950b4e106820b064e05c4197890305a6160428642d3841a082c1938171121e028448582d3065e173414288d092170834105832702e2081c0138019120b02f4840450d8ada242a169c20d04160c9c0af8171120a0cbc2e6890311aa0b541a68027041200644a88929121215d448b88d9017a14340528ccd1eaa0b4c7b9491791aa240c142863f12a5243e103820b2101173648188d5041a082c19f83430b9a2114484490391aa0834105895912060cc419e8945108a243a481c8d512b2081c48b82ef06020c3c4988903133a07ac3be94df104e2fa4292898e922f083410582d5122e08dc4a2832702e200ac103801929ed245e46a8959041a082410590a121a6435c1678931122a267417b8902922b0834104830910ad244e4268eba920b0834104820b06520c9c3ae91d891cf4284127903291ab0c2c103820d058654e49c4820d040e0c34a7982c085ab0b5413e88d5120a120413f88e6922315a44a7490585da09fc4bf48ed8a3e4872470c7870ce1235616a82ed092611fc470430592a61e0c4cd8941040e082c48690810b020c12468c8d1121a266c70e899091a31e0431f890f132605946b0463d86620cf448345cd92b20ce4499453f92a60cc44a0431783a609e2176c0e70cbe29c216ac2ed122a083416a83170512244446a431785aa081c10590810172245c320891a85ab082c10388ed123240fc312820d209e0824819908101420bb448a834711a217344828ea100aa14fc491941112260c5c3c1892117d6247c411863d0cca0b5444249218416081c8408019004e247614280bc8a7f23b417689150eee387448e832f1226160429f491b850a247a48cc24f11da082c176820921422464331828901d63afc2468ec29233082c103908105da245410680270032247c14288d5017a244624089190ca619c43c5878723a22484491891312c6246a476c2ed122a0cc419f8913218a248a182c0a10a7d0bb6182891111da434449082f505da081c105830b21fb414c12790d6a1a30c1448882ed041a009c10480190f1a0c4414088d5099a241405e80a51eaa3dec1678f72860b0c14106820921970b9c17287552193070c1b442ed86160bb4489820d040e0b0c16090c912460cec48293892a714326ad494f285db08341058845120a0c9c0e083290ea60da4476820903961d741768911218a248c18689212872246a197c17d065d4316106820b25a1430e00194a4a10b196413c4f0b85fe133277dc1e11a3e160440e93a110f6055c6d14e7b8eba1d54ad5832a97d31afc09e87c3100e22cc0ad918f0dd204649ec4b058cbe52524b3c5e907be23ca4aec4f5263123ee195832711eb18c44e348dd80361e2c97046678a2e199a46dc6f10dea1dba1bec61906fa23262d68cf890e7136c264914e8d8f1d943ab86fa8c071b1c30744bba186232425d9360879f32b41ed83ce8a33180c73d43cf87d20f3c77d432f841a082c392832e8a1b07940f188d8879315942af87190b350de69a3926a86ef0ddc77583d922cd0dde1e683cb1ded0dd679581a686e707ac8fb88fc803723ec28c801b06ee21ca00dcb05061e23ec00d837306ea0f244b395af12ba0de424088dc86f323ec00d837506e62c1418783c917d1006e28c88fb11ea3c2c47d908511f6143400d837506f2236c6d88532925f1e2c37e48db9e16431446d82f1125d43161408f0aa10b12341bb507fa78214cc3804f0b91f63c2a7d4c7852a313c2e28c88729e0b212475d4eb98f1a1e2c144492f850a24ba71cc1f501724a5a710c6cb05d5368e3ba85a6999b032c9938df485af07b43bd86bf027a0b5a582c8fb1609309601b8da297d30a144b34b058a1a14ec00d44ef893213bc0db92c093071afc4c1498d8d7e0bcc374457382ca15cc19e920e93070bd466649638e1607cc612496183d654da480cbe90a6923ee1b9837507e922668fa921a90e7237424088728f1f1dec4634667827e23f22e7c78f0999172e10c86668b8b0cec96c45bd864e0ca40e0875306d10dde1ba837708fe535c4ae451986e60dd44bc451186823872286c5bd0b8a144447a850d11f51446288851912c117162848b048b7b24044c185090b9e16f42e585c51132148c582896292033884284937b120214844c64e218a56147c47d4d518e121ddc39b496da77a347a4b4c0a51ac124ae0e8876e924f096483448578d960b9a3fec2cf1a2a1ff43f49500908b05c419344a786960d1c17c40cd888244f2014c7752489008e3ba8d5080370dcc1ba8cad06ea0ddc0668023059a129c4229019003610bc8d5401b8bd24064216802900360ddc02b8e0f01d6215a422c0cd00460ddc4228927085e4212493c0290602172c1bb822b10be091c21b90fd04a245d2422c2cd094e0c041bb88452296421411591b30a92432a422cb05059a2114253485f85360b9c172875d10bd21161ba884520fe015c232949f10e72574ad795ac908b) (q (ReplayFast.packedGroup 6 0x25ee28f92c48d871b0c931497585fe39eca3582e90ea643224b7c78d21921faa4b1c6b30f0a48c24acc30d1d25254e35a86ad0ba525464a88a790a562e024a8c51f0a4229f24a7cc470a562ac244cc8992815252e0a990f28d4f17a402184c70d4d25162088944929309943a79340928b162c22f4943878625e24a0c7191c5924862ba892091df08dc47793de927f08dc9d949378b1605cc49b493d80ce2baa49dc17d0e4a4f94259832a9273243c0d4493783ea4a7a49ac4290c5e1d0a499d0d3049e413a498c0e5005924ae2bf84ea925307c48c94925816a35ba491ce4b254d24860b292c110d6390a48fc453249a16e48e2400180020034095491d8e321cfa48dc08f28ed24669f28d9f265d245e3b287570df9187e05880f68c3b187c2d4861c922300cc69f46ab8c0a49ca00dc01b0d551c7600d871c82f7006c0bd431580360c523cec01b0f39243e00d93588e2b006c38a46c580361b123cfc01b0f3d243600d93308b8f006c2e3490b80365452484c01b2935113e00d844e920f006ca5a49058036530241fc01b107d240e00d93e291e3006c9ea48e38036490246fc01b2521236600d92ca91af006c91548d5803649ba469c01b24ad234600d924e919f006c8f1481d80364792016c01b0059174e00d85d28fd3261475747d78ade20da3d0c6c90a5e4c5a0e7c1cf12551e5e29a83f88047079c011471180d25262386ca211861192629793628553174415445cd86065682286c1450f2d12fe3c19236883f195c20f40e38036097c16a80e28273081409c43a5874a542a1ffc35707fd111e1ec897c85531b3c154432f89ae12fa169c1e1247507f607294ea836b1df499d41b38bc2191a00cc2d300321e1c28681b305aa097c2e6832f0b1e07f43a181b505064f0c46c432f8b9a0b54286823704160cbc00c81b305a619240fe91c905063d8c46c8447278643bc2c688e28c930a1446f45cd85aa143411b820b065e03ac2e691c91ec603bc75f45cd85a600643c39367036507f6142801983fa06cc2e680b9036600648ea916d03f91736197820b05aa143411b8207207e082485081fd01d6178c75f805508d6383a00cc1b30b9a143419782d305aa174401582070b7e082c00c858f0b1a20f425a8649046e420487590e7099206947ef464985aa261c9e1894e8b9b0a040fe450d85aa097c28685cd05120b4c9dc81b28b9b0b4c3c381b30a1a082c103908126ce4722286c1b305a65494286453fa7de02e4795450d841a082c16992d10b990cbe0d9820d04160b4c968832f0a7e02e428683310b9b0a142e6450d8e220cbc0d9853f01720a14286453f8e1a082c0d982d3065e0834968871127021924142853e8e230a04197470d83660b4ca91832e8c93121c23f896e8c7b03743f745cd9282121c49b450d92a6121c4a4432f865e0cc42e682d303fa1e1c0d9850d24962542286c5cd03660b4c103820b0a1a163c48890448a1b14342e68489129114362e6832f06622362197c20d04160b4c968850d065e250a286c20d04160b4c968850d11e1173614181fc8a1b07f4106820b05a64b44286877d050624ca286c63d041a082c16992d111ae07f428685cd124918f60d9820d04160b4c96882ef05ee56a449945cd841a082c16992d10412499449e852b03d21e1c0d98f0b12664ca449d450d8a56083410582d325a2235c0f481fd040e0bd4141893306c22fa441341fd85a606cc9dc81fc865f0b4c10682070d660c3c161430585ea2fa443c428d97d6494c13341b383660944106820b05a64b4416a8237120e009c00c890f014202f44a3828d17d60a04499428d841a082c16992d110561f2c201893f0e3216243a18787272a250423f893883fb0b5412f82888367083410582d325a20b542e8802b040e07f410481b311a60a34499863d060a2fac85090d3207e03ac41187f5269e24e414289410c96099406980cf091a24d475f803500e61ea43ca87930cf2040c87490eb07564a82146c20d04160b4c968828111ae124c1418940836706cc182820b066e03ac75f820b040e40fc10490a10b7e00644b38ec315ca439a0d9c30505a606cc198890906163a4a0d9c20b05aa0a1448682092142192c467828112123afc5f581b300aa208c388870d051a1fd40678264851b082c103903f041a434c10490a103fa43c475f85fb0bba00d43eb88810f421fa414693a2860b006401380bd121d0b4e1038027041600641978905050a0cbc169890311aa18fc182432f8a1a235416a825f0416081c2e690810172207411b8289065e159c48185d10c9223642b685a309022544876894b02e6194c468464985aa207411b820b0b9a143446a825f040e420405c828912060cbc38585670ba22fac41187f5102a4d3c9e3831f0372057c13286490af2168c876897b130e23468ef841108e207142af93fd03551436103820b210214348e4481d85a6240c197857912750cbe16985cd1206235416a825f040e082c197881d126618fc8408645128224dc05c88d7257612042478509127224d41bc926b127a3ae428a8942903b0cbc2e682d5041608dc877820b040e173416a8237207e083486981811206174401590810c8606947ef80ff0a1a472422b8c9521ce3104875450d8416081c4818645210218fc05c828512e90cbe169890311aa0b541038027041600641978909120e) (ReplayFast.packedGroup 6 0x1a32251c0092379122e0048b7488730024471410f8012043a204c00924110e8600488ae85a30024305422d801223520eec009247d076e00491f283af00243b741d1801207720e4c1e506664d7496d415187a605420b0c47526ed0546232805710aa1252097c009127a0f02068d305131d033e95386b8811316b4206408585ee150202eca3718da1204515405b8cfe11949a288408013016c2a2800880b7034402e805b10dd017600488bb01120174216808529124064711822d081102163b380d105de1d6402d8dd480bb1d9c06882ef0eb2016c37f8009117602242cf859d15b216442c98e5f291206042f3805d019e353c9f6800d13f1017639488bb0112520c69b8e4d1c4619d4353405b801203440a8805d010a046402d848b087204bc2208d1680b710b400480d102a20174042805b18821d42097cc410872345a042c8bb011200d40268da90bd60e541e3840900b602143dd405d82a2002445d8089025e01746d4840900124ac402d84a30db20214510412f8b3e0f1c299948880bb22ec04480d1001207240e8859d025e17a480c842d0b2606040d3805d1a92054c66689f8825f00240688d4502a604ba0a8c3e9001203440ac812e8013034417780090eb2167c3b3815105a235fa0a8c00919a2034445d808903b607242d0815102a6058469c822d294e35dc68280f7292e35ea0b0c16100b505460048d2f00b6002466880d1010a22ec044811908723414116848b1ae610b44388c410dba362a068c009117602243b581db0eb207242d0815101a20e846688d0503ae35cc69c94a700b635dc6bd80f70a85075e068800907423414668815103ae1eac36c86f900b610e46c583e51926137c5f947aba56205421d0c545006a054402d808525621eac1d0454581a215123ddd44526991eae1e386d92699122e45d80890b3a34ca0b0cd730bb60f947208d7d28fe52846c581611acd034602e88bb011208b400487ab19da386c6bd83df0bd2016c04280d1288e406470787dd0916510a02ec8bb011216742d0805c8f5722ec044822d00b600243d58cd11ae600dc1ef842f0bb60e04419879900123344042866c8f571d44217953c8ea30214672864da88e1f74309c7990cd9054630980091afe0544204c2591a45054632681511c4622ec116808882a3522467980091afe0dec2f483f307320544479901901de1024691464d801235fc67994890c9a016a204c59d0b421022326c5a1010a0344a2385dd1c1e1f7407587990c32198c50a42998d020a62309c1d7061e320a253c03526990e7e285852115690e0e6018517153d0dae62585171565075e0ed81d70eb2167c0e481d10ece0dac1e383a10c261c0c62b436b8392075c1c18cdd001235ac0ed81d1073e266c30984a71bd2046402d836b1981129e45d80891a7208b402d8deb1a1e03bc7ad439f873e1eac3ee864c873f00d46de944919690e0e0048d6b19ba076c0eb859f039207441c18613073e14d2097c05b025e390ca23439f8db200d445d808900b610e40428d0f269a08b41f28de887071d642cf87670a120b463818ad882c3179486340d58bca4aaa067c159188d002600482310b3e033c444853515b2353c6238e5f19e600cc02d85d9073e47fc56f8e330996513472640cf80121d9c11887590df9002602d823101aa22241b588bb011251fc3b581db0eb207241c180091be237a46d487511a1d0026118888901aa0dac0b0800907060344019947f02a601d43d491eb23ce0b3c06782b51bad033e06a815301a200cc03a87af0f7617cc2eb80ce82c3167c1e3922f0a663582067c10106e2054c00480d10066080404288bb00ea1ea43d787b323d61e4c3dd880f112e479c2da80cf024e129c30d82d102c21b84908438384620354444836b0012080404288bb011251fc6728cf1294e48bc1b88ced078e175c33586230c320ad4446942319b10dae004808528fe167c02085db06d633c469584c90a6614d41e3838286d7176c02080850b3e03441f28b011ec614d436c9293112a1ec441c807506d6054c2648df09ec7076c0eb81c903a2184c72685b1290134ae0208cdd19e233cc69594fb0be53aee70c85d2999b03fc080843719993ae633a82029a93351421b8d489c87487c6de43838db24e1c1c14b0180b60fb406880850b3e128c4888b01291536f601a8dbc9c7f00941234515935e14544da4e1d8b620daa6eac6ff1905367e1678d14988f076c0eb81c903a2311a6b0ce2307da339269fc041025a49ec1bf4a958bce2a52649c6750cee324c6be4ccd8b3e16746ea94751c7d324ea508d669393273c2b689c8991b1acc29a4c838b3e2b62623c61319e6054c6a7499b82aa055c66e48bb933622ea620c05b0a9204ba45dc8bb188e3104a594c478ad216742bd857916a1310645d859d0b024f4a618c4811831288601f934c8c9b511c02d428d8c9a0a3245dc99b0ace074451093ef0b4222ec2b4856d1926120452048bb8b3a1684575848111752cde2bc8c8c95d728ec2bc8a4c94fb4bc49a04a2193362882538c2850e192886222859d132126769308ac30a4231c24cdc5672939264e63f856918e926464c885790ad2320a4c7c98f167a15b459b499198f215b4639498f8ade16046414987930e15eca194987966e15a45994985966211fc59c497f8f622442068c05500ae03424bec01328a5)))) (q (q (ReplayFast.packedGroup 6 0x2d9a92bc25904b6418a7a3cf4704ae3e42425c4491095494e7b082511ef5493e2db85c30d7110ae215855508c149361f58ea4a4930f441e98eae929700cc4a54bd787be2f5a61ad06520c618a63148c34a06340c41289032a1bb178426c873121b930d6045846528e219fa5ebc05514ed2c8628b8c34962718c41214b0797ae2c4c58383391641490675f82531ced14661b68518a47f18c40eb484b88ca16644258494a477095c12c8f7aa46f3d2c129904a99c7002467181d0855b1b540a682eb055a4992918c25b04a23db2916c25b04a6435a66ad265278a3352482c353120943ee75582591d0124160a6890524452f365e6825321f52f3679d824f1ec10e4e12182410b720e4a589c331067e2c4a5b0cb61179a0ce460b4bd7867a0d0c19b8bd6a45748ac6058339179548ae19f833117bd2a165d38abb150a0bcc54f50eb8b3a15041644ba7a8ce0bc417b8ba6950f50bc03b454da86a15345438aa08a9b1534a124e8b82ae056474550d1a1d64342908c6350ba5483e04c824699fb33f4ab28690a41312ec6f34b4fa4a2065248dc04512350e4e00a83928dcb1b942c0856d169d1bfe3b287570dfd47fe36a87fea3ef560491151f58eba47d23cec0af0f3947d631a8a469c271c9470951f38c1e174a8f4c78d0f5547962d080c49e0b007478251e3882a1fba7dbc4f90a693ed67da86dd1f6d22be3c688aea3b300241e151d783ea06a28e4d41b038a47228eac55d095d472698085c10a8946f618189530df946ce71781d0a35b170c95051ab8d960c0c7d4519789b6236a8c6c8db09be469a8c2c117005945b69a886d10ba545ae9c5853a9a0f341c617515d8762183a8acc489181b12046064c6f98de01d28a7c0471b3130a62b4857918512bae57585690ada29028a2c1ed134922662ec86dd1131450e39185d2a1e711fc51750eba50e39ac0ab8e80a1a7043c95050d1a50e39d2864cf850db63e222a6c54d05ea2e52863c645245943169e594aea09f308c56e82f1177905460198150a093412426d84dd2285412689f84df22b1408e26c8ff8a02714ac51f500f9ff24564265914e948f1b4c36785d28a2b291c28a4fe38e3a3e6e0bd85629ecf13e49734f63848e17241554a35a4aa28d2317c62f03ad28d62448a348def14949ee46f38de61bdc0eb4f498dae075a782c025029d3b1e1a18aac9d77196446f87cd048d36d66da8d8b82b2362a5e9cb1d066e2f4a719ce331d76462c36f91829d771b7437191849cfb1b748b4412da5d204b2732ccc51121397e7328e5f1ded399672f83d322e1397e1e883eb1dd939663c589530d8a1bf2728c0ab014e26fa687c0a516290dde1bb8d0f22b939367da94611f35390e09889029c6744d489986db225d27d64fa833914210a5e36e85d9052d38be1fa84fb07f5388e19687231abd386e9018f989be327bc1788a0c9bd735843ae8fa89bd31c6c6b04dd7812223ec1204dd5811e02f26dec36d06de45aa683cd07173d34dea0f91289a6734dc6994db59d1e055c7794d8b82a6401a6bfcedb2a3644ba6becec702a63f8a6bdc08f269535de27b83c90b2535ce0a993b49ad70bc45e34d67843221640e888cf0a89358635987850e7d08ee11d8d5f8032085475d4d4f88fa28126a4c1cd038a06aa6a2c75d0ea61bf269ccd391d460fac83d4d3987ba0f7c7574ce59a72339458a4d39867e0cf45974b4b834606740e84b1b96360cfc19e8b4a9a6f0cfcac445a9806e01542d44c2789ce14d258dcc2706862c6a691c0911a464e3a699c9bd0686284248cc0910c664a5448c842a9a5f0f646e345a980e6369c3d485a928ad34ae9548f449a470244204819f00ca10e268bc5fb2169343e8b883e51dd9341626f8bf499e71b141164cf1a0ca11948314ced89ce48e2672c3431815338e27d83be96df176c6af4b6780aa17eca364a7596ce29d417b8b6e99bb00dc03987a9085e3c1266cc5a10181334e084802c99a303d407981d0999b178c2eb8f4a998307340e98116996b234439e4c9387fe2c62625c48d1895320e086814e98db334ca678e50976f30741788bb6989711f45da45e78bce33a2623c0b100591406364850096032c0412782591ecd3106317842a97e754145004baf891e53b25bac71d0ac50926192824896033d04129904292eb41241298f4890bb16042b68b28900705e40ba802c8a9b0bc417b8bae8a87150ca314403920603da09cd3d11535048614d897480b31c4c0f3852b21ea21d4434924906de05942a688770f92205443c880706921dec201849f063e0c7473e80810242046c09c93fb2422217402c8803279234524aec3ef12b92ad646f8a3781c609e2510c26928bd266e032806103a1263e0e6925923ae195c23b493d80ae0f6449e49818bb247a249ec153006601d2482c32103a1238e0cc81d091b7236c471902309b2403a471c4c10986405a46dd0132059235606884ea917702640e848af8d96496a444c70b067654a2437c1f716f121567178c390c8a318a3ffc30112091eee21384250c5e15823d5c6c90a5e1c0a3b7c7650c1218f41e04009801224f2355c0090d551dae00488da8ecf00249894759801250723a8c0091cb11a9e0048ce28d1b00246da460b80124de22f4c0090ffd168600494928b3f002497d459d80124b3a2a2c0091cc9150e00489808a6f002429b45418012) (q (ReplayFast.packedGroup 6 0x18c43934bf197e23e22a82c1a5018532de9e28cb6a9f73f7c1298f26a9ef17ac6cb54eda12609647d954eb876601aa11ec23d04f1536e21680c0988f02dc623543b8f324e76335861c9b3b49b49734cb79c8e0ef465b860905d5361e2da8d870fda029c6ce51a18cbe50ea77fd1a11e2a0f7477f51a187d60f7c8d050ed9dc6454c89e83e5273a42ac8a98f852ac644f27b4cf6904b6094c8764f699ed209447c85047a08e095c12790eca877039c13c533f8bba511c2fd943a9883024c62045158a2a4cfaa68c045293a04c4059802ca99f120455854c9a9fe117254ec33f06622a72a60c50315b152d695181c1253152b600994aca967291c173504d9e9a094c82654a784a2095c81e54a1806e0104746549f958e494e31f8acaa45b48b4929549da72e1c3c083810519a24e3aa45c1cd04f148ee08682aa9723024406246a984b64342351d48b24762e422d5c6a90b561a8a864d0c91f15526e1d58ad8a9330244a4bc26d2919411e823825120d1525641f863ca9271e34266548b9ef60964829548983f21e341b4548398fa249aa40c83f08e130866108b518af615e45a8547f8c06254a2a9c46108ba154c62054779f3e096483d547589d62ff28b2c4eb18013d1e2b4857918bd249e4938f46a07f19ac8c14c35a07e30d48195161a2ca3ffc262916095a311045684f9d891211ec502451589121452568c44508923e72533cad114cd51c62ee8d3d8bf634f25b8c8df04f127565b889d4986330c450353f3a7e628e623f84931471519e285852115cd519620c802c8e2b1b2400187850e2a075a634c47f18d1425e8458fcb0996425a493c25b124d51863358e5ca8af5564338525d8cd641ea654d25d1951514e32f94da8a9705942a5544f875a104c2e9544d934a120455151c983964722a24c17b0ac951164d584932ab5158638e8560a88718d44a946fb8ed21d6c37d5439a7c20b229cfc353021a4e7a8fac76523e950d66a18534a7e729442408c9ea76b00b4086c10d27692f4eaa18bd2a32f45744684cf5882e05fa46dccf511b613748cb44238c56108a680cd010b924fcaa19c62b085150c63c286fca6a32a8c23f8aa88c5f1e249a8462b8c5618baa17c4ab2add50962468c329dfb3bf4a18847d15a5495641f950a98d74954514848118d52d2683e8b488d631ac411649ab936611fc4d546f38c6218b437954239352124c5634fab889210cc7d55405a80a517aa0ec7850e81506ea4a947b03ad505e19094650555504636588f08dff254c37f5405a796480a9d9c57b0af22cba33ec019013a19f494a492192422ce2994ca23092631d233ec67d00592d065a0848113954c8641f847698271d7c23b4921990e304c4908c7e852703fc14951c98386069a691d41b1a45252e265894a85af0bd416b431580320c526e3c1eb265126361ec8dc684e709cc8e4461f8efa263206cc0d90c3d48f638f93b29c630124718497b83ce48f20a2c145264125be3bd897a860f0c1c4b753fb8aa211442dc8429004a16ec25a42d184320b42149c20105254ca628793288cfb05d433e4969867a25a23a8c3530ea1021628d808491e3501447845c78032171a9f8c481157d30366068a02a7df305460b869d181d4fb69f880e89c3710b470d53e3a81e517c24593dd834611629eccc670902288a9dec4452779466600c9198a33f11148cf442b885611729bcc68926f146761749405119d465e262919723392436a02890ca7ab319455e82f718154f4e17b82f315194f1e2209126a77b110489f53b5822207429d9c2a306514e8600c8902a7170a8419353878e8a24742c9451d8a3a302428f8c00a34f2074281519991b248428c6c1ed154133d68d3918d2332236a5f3cbe719ea15e42bd8b3c96432c84289852915852c865908aae80b315bc02c5385a6c6476a8b6d16d03ad4dee3c38742a6f31a1c08b5363815e02d4016536182961e7296cc01925b20b2a9aec81d19a14d6614d9410a6a31c640eb534d826204cc01640f783ea02e407b534b9de60fac8c1534589be132c8b0533b8efa0d6a998c04908ae35ea993c44108923e32989c38707e94c1648582eaa5f7193c3288953122d384e9f284b31c250b4642c82d0a5e319c49358c9aa5d317645b352e19dd6449c0a98ffea5b70064672922b03ea35bc24592d98266390a968c3b107663f8a7b5c17b0abd095612a824b1ed5475e48786a694b30cc419e82f714b12c2e198833d16153e4e8948edb20a63d6c899424da1de3e4c126906a973f16045934ae181723cac8eb481f8bb6207c30a4a8395062e7ca1f8afa95b72b6c2b68ae0a01f137480752cf83b604d25a2c5211865261e5a289869217242ca88459d8b3a1ae2965ce2f0a694b0629a83fa8da31b4430752b18ba64576368915c8037006400d873ea557020c12880c68fef1fdc12b92aaa53f175c94f52ab8fee093c8784c458f0e19c43af8c44a53f17ec543485d90ba52e459752978eb61db43384b518ad22d423f3c5fb0fce479a818d031049e095c85052938bba2d9a943d28707d60f7c8a05291903a01247174e538eaa394a943cedd07ba3b9a1cdc39b18ed49ee76190baa4e717041e24f6d849e09647b6526f84a643c26e3c5dd1b8d3a769328e9d04a23a82932c24f04ae3afa3fbc7f72095498e0ed9396a4c333940b8922a9b8f00d46e3525b806a) (ReplayFast.packedGroup 6 0x22fc8d351e3805a24c48f14a05940a28321e5c3cb1d99551e04a806380c603a2aa1c133103a5362a94c79f2a31472e0fb831498f731ec24391caa3af04cc8eb46e98ef61ba2a53c2af2a7d3a2601b80411d112d26a538c5286b32d242438358aa4b4c64909941e96eb4aa4a3e85c316e9548e27a92e6946b28d46355519839a07140d34eff87b63bfa502c47f09262812a80cc6308fe3122a7dc77b0eea1dfc661493181c224c2a77c06108ed473641f8f0098f729148e68c3898d331a463d54db8eae183a4e1c47f13853c061db86d087b70fa41ed83e71e0153660d0819b03a1534604f881ca99f13d4a8d51978ebe465aa5fc0ef1e79529e2b68c4ca917124c65f541b82e6157aa09c019247a0c9c46f948a956b0a8455a53f1a82643aa8fcd1f92a01363e3ae87650ed245b209cc1391b1d4b5e8358fc1030e3cf28c8c4930a1614844d74ec9843221640d1819d1336379271fc0c30266067c66c4de5834606743b34bdf866e0d0c5ef482990524b5c81084c720290f666f28ec923220f648d4460b8c620c8c71f860aa7db1c742b2537d8f0e4d9439f4d3f816634fa8afc4410866457a585cb0b2a8e2c5a2e3c7870b8e19c294ec0550bf64a729bdc25f1c054dd636f86e31f754a3e5d4848113cd328e4cb8ca30ba548fe20d8592a453010401b8e8ea093234439f4ec78af613aa45dc0951175331666287de9b83005c6e04e519ca24a3a52dcec72092296a763c33d1d8d476636e85d912952e3617a8b8c82ff0f0c8ec801d02fd393672692291d0a0f8473c522987c60fb47cf5221875a0edc2994d0f9a1e28028d9c33f0c712ec660b8bb105e22b2a68bc5f91a2d467e15a8232a1db31242408a1ea0930cfc536502386461c9a16cc2d91c8300646fad2fb2979324e80481531de92d6e0a58b5a911f07c46d141b38366223a5adc0e529dd2bee8248ff120463ff254bd415247e18421b5ca1d05ee269a16cc2d90a760daa4fac0a507ff0ffc57d8a5b05ea2c7a1b5cc9313ea2a5c16c836b05062a1472385391bea2d6c71b4df585b22a5c4fa8283150a391c29c827f06d61174a2f8f6893eb0b6429d89f499431d5ca4349f593ea324e1b58efe93eb08cc54b82d905062a1402382851ca624344fa8653290d31466288ab305ee300254bc2d906d6198c54b853b21d92a5e16c836b152e14ec9104a9785b20dac11980470a760a143318ee3215644f48a98a97006e17ec04994db16dd2a76220919e93eb2fcc9d882f7299e269a20fc3af083e113a4bbc343067a341a4b4c1531c81235613f945e88573e3412990e6881327d419f897685b3102414283fb1ca60a0c13f823305b210ac4b4922d11aa234c6504969a6ca10ac4cc823307ea4a5c1fd836b050a006423085350ace163c7238e2f07660eac9f6922d13e2084c48781d1034225a4179c48105e525a654e92bb289910ae1fa83fb29b210aa382c2c5021a113a215c3fb08561dc43c38705245a25a42cd8ad092d31534469ce470a691c1614281fb07ea394c94b83fb06d611842b3922d0e0a00249f693748e0b530c0af81cb05d627c42d388770f92120464989691bea307a215c28503f608cc72992970ce2193c916842b11a62b447cc8705283648a404b91b291a700642a6821505ce0a7c46c442b8ce2193c22e88d3013610aa469c3f5252e0a1491480091c5e4fb40e842d9846609fc14183f51ca60fec204945f1f32117416c937b11aa536446948d58a9a265417382eb04260acca8c48d38f0e517c22e8f99078e198c4698b6123a20acc1b58285035e159c2758c0c85b30fd41fd94d9081209fca2f845d1f320a0c1fa8e53078e0dac46a854d1c8e265442f82d90789235613f945f04660a1433188d326f61e1c5b0859b261a2354606537b84fe4d9494b86710d56193ca4b937d0132357a9bad2cb03a125de508833113fd1026204828307f625dc29a82851c8e4bc62a68ca1891227c24bbc3fb081225dc29a42f3955a341c5dc82f319412ab619c833f179d25de1fa929707f608cc023828304fe0a1400c8e471c5e0ecc27a83ab13e25344556890f01661d9c01681a3022e0ad446d8c31090225dc1798bb28813102496052418eba183a69fc00900591026119828304fe102254bd1531dc642ac89e914b006e17ec21b8b6e8813391c02383c706d60a1400c866307f64a5c9b283f51c5e0ecc27a83ab155a243c2048767229e548c0d1899911a64dec5b048d3a2663b6c89390a7006e5582204c2850032011c94b8aad121e06049b2842d27da02cc9f1802d11a6102408b899901f2077c0d1828b056a4dd422c8cc911b64bc4618877106c2209c4038d3f152e25dc275918f15d612045d94d3fa24e34fc7f74aad83f62ab2914c67107ea0024aac48c9870223245b750fd83e2079c4cf4aa7a7e226a254ed4fb02a649020d9d2290365262ea5390fc8a27406489343838bc233e4938436b8a120a0c54e8c7d0e024c5c36483830d660daca5f833f13150e0e1c185290a262a9aa91d139219a011ca554aad8b4253c254ec50907f52a3e54e8aad06722a3a1cdc39b0a42147c564529da53a1862a8dc59f095d51461619451059530367ce8c0c873f285c2408c3e86d70e7c1b5527da4fa14028d8c433088a46c2866c441219954660e183148157546405580a71389546659980a5144554562fc84a68e4f))) (q (ReplayFast.packedGroup 6 0x19e0fa820d01e6482c08685bb26c60aac245814b00ce315c42a439385de08c4180830f0616216c142839307f20fec29689270ae70e6c2438e268a5b166c14280f5119a012468491e50396053c27f83c901a212fc2968573073514b68d88c14872708c442d827d16b24cdc187830b0a5a08bc14282ef2a22249c62b908106b2517c1c98b5b0ede166c2818497124114b642a852d2ae12e7610680f3016a02bc5a5810d234e053a5abca5b0a4a2c7e5ab8c2f06862c7a5acceff2ae12a0e541958690b74894187822f10b607d41ba81f5041a03cc05a810d26c614ec29a83b32bcd216e1188301061e0c2c912850905de41f45ac885b17ce14ec1f78ad118292d66142850905160c2c187830105de03ac42d8be71eb630542758b1b090e2d6455482d7173941f6187830b0a120bbc14280f320fa2f9c29d85350756073a83ec2850a120c2c177907d2ae20fd4aea8be7039d41f614289791a12535c83e522584620b22223c45f28be111a56fc4d715bd2a0e1428d0d150630b46158983155137163ee8799244918163028dc49913159c1428c8890ab0a14a638854a93f01246bd8cd0a18f0eac7dcce57197f1904a5d4c899c523274aba8e1e829f019c0a74921850a4c340688fb91f5619ac4904c859dfe2152580c66b16cd111e5808f6d088e15622b9c6450c8230b45aa8573197d14b614290c70a5a2d64644863f1909431e14290c7050a527aaf4c6c90a8d2f3e23f8b0d979e2c341988b18979f0cdc19e8bceabcf02bc3ce9569903a534a939c0db01ba49ccab455e580664ba2a6ec53529ba14eaaf1c4f721a5408e1428487157115062a0902303ad5786a578326843b17ec10e468b89fa182434586d6abbf517c2c253a1a7425362a5dc47b191d483e9078278a7af0734a5d93d6aae30a1442a5301a60255c434655dd8cd64252214c43320c9092635583c2839f13ac70f409b813610a40e740998132073c3188248a7d302049f44d439a86488a732c5d70cd6399453955db80d208caaecd22f2ba20b0a87bc1cf064a2a5a83cd079049e43da888d131222242f48c48297230d45be1048069005943865dc847f178d3d6e8b791871eb641aa82dd0e1049e416aaebd3d126be1652880d099049e4402aeacd092a59574e9bf8dcf107d57462f594fe983b307423f8c2aab9f306423f8c22a27f44fc4398ff8a2d33adc77c8edb052e3b2a884d0b322d2442414b91268ab7096c75044298ab610a27b1c099021a0c847b14d8f9b1e141aae6cb2b090e2c8a5efc88b00ed2cbea5892a719c92c265ef8b2f06722c22ae4c2852b91572e1208243003a49caae4d26906b1571e13e945e96af0cfc19e8b568d3f176434f55c58bae177c84e55c39de641a49a5927a9f733ee412c9098a46f096c7a54f6d9eda48da34fc6db0d3d57060e8810d26e14f9e43293e71d4d45160f99144822f074c08b8930ab17517c84053d9849e3dba9cbc4eb1405439e12790e6a4831cfc9209048a1eb19448ae4cd98186068c66c4dff87565202502ca05092637fa59bc56d166d305ea9493d8905343e44144c1589d6305c5508c150eea07b487a514583e2451287ac4eb21ea2e541828aa095b7055456d4fd78f76157a5a1cb430902273a0b6c16d035503a604680e89a7b37049cb482994ce20a469e8fd69547004c00f94d095132a24551513b898a44eaab6d3f30d3a05a2168c2d1045154b61f78472a9b71d54a6d5185921e46129f6d24f1b2e4fb2a94c47b091228baa46d5570b29522eab682ca998309e46608a36a8fb0eb4990401182021314008542f8ad215e4a455417809a372275dc56b0afa32ba6f8cdf11365388e48a8eba976f082c71145438a8625f25cbcb97176d0d6683e8358a8230064a9453f5820e54b29b8c099282d3eae2228faaa37b0c0ca0842d78a3e0b5a6e3c2f71b8d3c0607293709be7196c780462f869e18ba11ec7771be5037e06f823c828f051ca174273839a09ca12ac62d04a9334e1068cd286fb176c1be4be985ea2fa267ec5bb19f935de0e58d7699bb0f7c66e4ebb8d9646f2711cebb2919359e1048d66847708ec71149638b12258a49ac0931269006e3c2801aa1bb112c86e4a7787be29da7a4c7911e912d465a893f4a1e7525ca7a416982d2124c879514d8cbe451ea6891e292ef51f42dd92a8862f25dc1ff429f853e291c17588df062d18a68a6914721c218a48564b9785ee2e5aa68c3af2ab1278e87e90f492eb2e3c24989e2849b09344ba4b418396074ca6849c39682124c4e18b409eb73d6c77a4a5794ae15ec2b4958a956b0a8c55a55bf93e2124c63655bd844609e2addcdbb03a623aaadcc21f146d56de11791a1051156d6aa08534820b04142834e7d9cfa459aad9d45501864d5415554f58c16075aa13d42729e943f60f690fc84ef087c144425584ee4c02126c255049956b6ad683faab63087c72355af8dba2602ad6d2ff0a69363e3aa8d8e83fb08940a481fcab570eb430755a1845208ca484ca47121156261fa941f046545de8bb934aab074fc4155517787ce0fa477b50efa2de45dc8778629217956061d6865b08e1027e0b7809eaacb1fbc239865b078502fe6a480beaac724c4aaec83f0fdd31ee5228c7aaab740948e084cb236951f6a3e817316e954969e284752a4955664988476aaaf05ec9f645278a4e14a4564554d8e1e) (q (ReplayFast.packedGroup 6 0xb742d05117850a38a470f82f7193944560fc8368a20f096412b8f5482f705ec25a50d58cd641726d6c20d1b5a02749da50a590064a62523cddd148d41461429350880b19d42024fed8f0a4e1a7bcc6b3061e50c24fcc1a5293901b6006806d13f13b662f5854e9b2b1c4498c488390a220ea429d4a302a6487c03b466f858a414412b9114894f0fac02a85dd287a17eca238883094e1f6c3ee815523d61e649d18619231e1afc3378d94892b214c24a4d7783ea100a163c22f058d2a1e18187ea887f463403a42c5a24a08c48838ed9058a3de4224822b214a152488b80310bae48bc1e3843b81de2c02162c22b214a10ec11882c5042a445414280eb0462441c07a80f30502449476c85d70bf610fc33583eb0cda445c543888d1b8647ac891874523ce1cd41788c2c887708c421d91a31fd910ee86a843b1aee08ac1449125214a097c76c91a98bf616d48f5888d0cd935de88a819904f6375c6bb50d5a85643541289114887710ec7f682312347441c76c803302a6468a5cec2311739468e1159125214a0fac2fd80552aa14476118911b8456378608e82d88877011c11891151bc203040619505229e024c2e787452246211488e843b16c1378688a80470462081c6f0842d234606640cf81a5026202cc891802d0e6a00244cd911b05b2114c88e86231cca44928d1d115256e35de12890d4887f37842a4843f1aee448a8c6c3c7245d3c0e229920a87c70f8c78d8f0307c23c5a1f1d18d07c60f948e1518da3520fb48d151658a12552456c516191a2484287cc02d044a0aaa4a6c75512990e0e2208382a1c3123c5114daf98fa5382218cdaf0861433e9529019219d36be12b8daea19f095c8b0509784420a2283ec28904df09bc1194b71840e0a241158b709eb7578c0e84f4f9a8a1cf2790c01926c2476a75cc3112b51395eaaf86e30dbe4272712c2df04511bee3b481d51a421beca604be1839a05c4907437186e23ae2358c3eb1c050c965f0866b064a48da104c21910b208243584da1a9624a646724d77834a498a096c67701fe04b26b5c18525a5116e208845b272656041c3871c991313ac603432584ae2f8204cc68d064a02643168d5498973c841278f1c92db25b468c4c1d83e6463260acd6b15dd2e8e1428efd2a560bc46258ba2979f391c2a64a7d8692032c53e444b89b6112ca0c4b9d84560b625acca1d014a2cb25abc58f035d2ca6a0f94ef0451045e0e681169623541c5964a83a1e655ca033c30f00cd216e3aa95848b1b02e4a4e406780ce1634a888f2b0d16216c2c6c58d017252740334a67979e2f4a490c245048218c46d048e78c6209122c6c58d00ce5444795868b0b1a216e13e8f2b00ce0ae4157908110ab1c3cab9468b83ea06b40988133274116360338019008a246c07980f519a2076c2c680af26c6069440e80090e8a14d456c83f910a91636a2e80668ae74a9ca9f85968aab29745948ce7164d14b62bd93ea89c3577c7a744bb891a2ce2223c61d112a1ec429080768853375c0b8940e839f115c3a2417d81224dda033c2ef06020c3c185922500ce05f42458745039e122c3a2858d1536159c223858d153602e40fa9337242e0fe46ee8b9c839f02bc05a820d061e06749ae853482fb019c912823102fa5444106830f0e8a073c25d8589153613841fd8387124e10a456c44e1861e520a25dc30f124e0a142b94429a19e55dc82441cf8e8a09f411795110006083418781cf0b1214ec29a8a9b085211eeac5845c88530fbc1c385070eaa49020e7c5090e8a159c13e800306160bbc0e7958b0c79073e14281ce82fb019c912830b061e0bbc0be80b701621d142b3858908ae2a6c214844787f63bfc25d8c7d22c910a6106853b0a6a0fd4717844682fb0c2c033817d00064894187830105de1d1446692e508520fec6849331009218f40628091065a3224585847b161910a6033823102fa000c187827d01e631f41428359208e521c9bb417d80ce05f421442d7867a387a0bec30b061e0a143a28e070a6a164c16b8e2f19a205f4585848717a510a60338003244a0c3c1808231050a03ac3a2853b0a6a164c1e394a5045e09f407980f505ae43e4a6e8e2f19a257042aa88e71d3a0154479852d0852395a16bcd091aee527a033c06705ae0c8e05c848a85af0c2c187823105ae0c8c11784e116362d5c49344e1850a03acae18be11c4d0c8e1188301061e0c2c912806705ae0c8c58d8b5709c233941fd845704ae3892270cb1b16ae02c42708257212d13861428791298e1a2c8799046864708c4187922500ce0b5c05b80b1041a0c8c63e8ad907f22074223c3b3005a0444668432381d608bcae142d78462216c8e38e0704fa08bc033922505160834185830f06020bbc4908b1b21022c1c52d945f05460a84191845d0a6a139c14284bf2a22530c28480eb06f60e241c383ef29a6111c2b385952ac613ac2d39449183a21e424b82d710c2138434e90e09243471c14287910a1214d4273892107de13e41d583b108ba17c431593f10ba5248614280eb088e2f842b38a8290b7381c1178067244a083418780f301ea02c405b810d005a14d43b7c3b32ad114b65338e0f16210e4e3988c5280cf4894106830b061e0c04118828510b609f43c8839303ea122c079810d26c6019c1fc8009075e05c4ac1406780ce2d62245c1f506e9) (ReplayFast.packedGroup 6 0x17462e88cfc9aaf004ca68460b8ebe182a69fc019209134f60ea949c9a434144a264679a3f219e267fc4110c79105e2e98417233133ee36587fe99df086442c8545133646f266ec30f25f5332e0f685211b451b9e45d824480ff01fc3734bd988fe2f623f4c7e9249249321e8c3d122920f4c77343d187a20fac76f4c9b9ce2326c7e884c52121326e26184dd1f912fd619e8f9297af457429a4bb7846e0cdc9c84a95952a54025bad59107292cde0918a54952b11f42468c9e9357159c22f80d092cb3a5c1ee8e90916f269c2498ab8910f1dec3c18c089107124c603486790ce2582430c3e907ce3b9a42dc78b28ad208612790e48df7093c7f34669a45e117232ac1690af24fca326c32f2ab50f8674c902f07c21954814864d1ffa1c0437181591576195441083fa87c319548148821202e0f848174655a05e208480b84410a123a643348fdb0caa208480b902f1d321bec42d888324e1216e4109017006e3a62334c055006e178431383e50bf620c4ab08da7184a21c48f5866903d2221c8f3482190423a62428c081006203bc0448dde904340bc2eb88211e6600c41f580ef0cd62d9c7ed82590ca92086410866b205d2116a438a34904340bc410822b1fb604742fd842d08a6115c80d902d0bae19b43118891113a191c39a900c904340bc165864d846208bc3268fd08df70f74817464d9fb617ec326469590a2225a32ac22b1fa1179602b94292815138e0778e0489a703bc9744497802a024caab43f780d6200a1d3c1cd038a06a2044c8490f2a015c2328089074d0dde34395e285e720746c742c58ebe332464d42b9a4da4c641734271a5ce0b9a125cd3d05660ae415f801903aa01140cc819f0262092c10a82711bae08ac16282d90512133486587530eae0bcc04680930b423c1431a837709fe216c2e9915d239a28521bbc3f708f22852179c019005a00241fb80192ab22852162d22f023a34fc1fc4271842a09fc11582b9057e092c0cf81d5033200643cf81d102620acc022827b04e20b143b2875f0cbe237c173869506ee00b48eb80b309fe04741794377849606940cf8199003207544be8009029625dc22982f387ee2852162c2b9057e092c380819f03aa066400c879f03a206943a2804504f2024430888cf103a17042e486311e9109c60cf819905660754422823b04720cac5db84390eba0024307424b8a1204c40cf8199034a0acc15c82bf00320754022811904e2030401680091336092c2e79389099a56a4162853b0a6a1d543ab94db06f617bc1e391470296328c283849727e60bcc8888aeb285e05a2179c73502d2138c4308879111e368c0f689aa849707540cc819f008a00640988271005a266c15f82b905e6245c00486031a8a0304159824b1bae0694269845306ed134e00c84590c6a17bc72c828885e70ae41598045003204c4138802d03aa06640cf899b098e0024060842d049623ec6eb81a5057e085414482d90e8a48bc8e295a326ca0f1c2b184d313e20bcc8888481172e2cdc56b44d39c9e3e8c26991331cca44a2269c2511f46438c73290da898f0524172437783aa06640cf8045003204c4138802d13360ae416c824b05120b1600493892a7509c60cf81d50166168408e827127124b2c29d42718572092c14480b32235092e0cc82b3057e0ae4022824b0032067c0ea879f03a22074138832b026200b44cd800904be069413f84c72712507448b8279042a4a545ba8479058a0d16502833f27e50b1616283c7245e0dda162d11102d20d1416284c309a645f2162c2c50a0b45fc86087fd22e5134e26190b9052e4432263c01903aa06640cf804504961e7c0e8881d0a690d1676d91352266429c8e785df1c0509c66a28534849700643cf809104961d7c138424b812200643cf824b04e308ac13c424b812200740cf81d5033200643cf81d105660ae415f87650eae09c432a84cd05ce475c10a84f70d2a2dc2116c1a50e8907669a991370459075605081d50bca20848d8929703b20694282824b0522134c69084c7068a216416193ff1c0e03ac67f945d078e33bc2168964849702844108e11282a092c6e645e583b206940ea82912362216402285e5046237f47338cfb211a15242178e488bcb505428281d9034a07541489297236221641a9834f008a131c11893f927fe42340758cff1bde33bc71e8dbf18da015423f8cdc8a0b076405086fb104222dc0ea82910bca069494b91b106a20d3c11893f927fe03ac2828cf719be332c66d48b783aa0a448d88859046237f47338e1d19f51bee0ea829123621bec5fa83df19f51bee05081d5068a0a446ab81d50522506421681d50522010c0ec81a5285a1f844508d8d1529141645b885883b34a5c9ff91b10ec61d6c39e81d505220d3c075835103b22c1c05c844116c1076642c8bd719bd075637d850500324a5c42c821903aa07643b480450a7614d41f7806b0a0e042c8f988be8a0b470c69086fb252e07543b4804500322b64281954d0a0a042c1d991f3a6c64ffa8e1cd2118fa1bee187929710b208641199531056650542f793ff2362216410c87630eda1da402295d925f2471431a80b9117e1bec34a83ef23e546c615f82bd2841393e72791350e6244c28d1c2571f290956238825508e545461348232a24b32cc2498a40a247454481281531e2543e6086923b21f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d41d69145068a1fca2aec1c70bda08ac04894970f46082c2a7855d0ed60fbc318947e8abb17b402391c50a9e36a43d186ad04164a041fc892125a21572490c7a31b5217b4023883d0122525ca5e837b056a1ab415f8cdb2ae6248475d81cb240a2d44ab7828119d63d24a30918099d72c6c52d85212245336e3d185ed0122525ca5e91c5014208d413d827d08ea45141a28cda99bf05c4aa54cdb841e1fce9f98a05047a1fcc12e4cd78416091411189528f47024492788a70c2209148a882131abe05c43d14ccf995632cc6118511168d32be1f7845896a32d442b7857b0b0232ba663c119059129c60f593568dff196437f435994e20d62641c1e11d052e9e17b94de972f1abc35b85d28a4f4f2c51a42a5802e0a948ce41ff8a4e07fa588d44f2ab9263648793e09287507c90992e6914b0f1c4a142c99c120b2212ad3cb28be0952181c30320150dc622994aa860726347e08e8f288e26347478fc104b23c9c1b89009088a0fac33585e306063ffc3ef87dd113a1e64539866d0b4a40042d68fd50c8e2e5c39883ef1db20f821b8c8a5131a3f041818fff06e209641278f271fbe01246cc48a5931a3f041818fff08ae229230dc4cf0c3526361818fff0bde013c41e900b06063ffc747898d078e2c441f7900100ae29cc44688950f2a1ec4456900308a64ebc7934b118cd60c0c7ff82311fde3a3c2eb898d078e401c6c5940d112a1ec403b80ef1e4e115c2d19008931b0c0c9178ffe86073a3c181803724e22c447e0900b04563f542d8898c972f401c1178fef0cd65032588d00b2882093c7ef900b07ca178421b864120062884a2f937b1fa90dc60c6842d089210cc22084451e4e400c7ff90091a0236a4747900507c2177c5888fd5201619ac1f585fb0d62186412f888d28be0dc47ef4b11838e06342208fff0866400c2168445201211247938da90032024c024949f119e2074115806519060b224c6c2311fdd0c0e1f2900a831b2c440c6830301e603d47478fc1006a0f1c075900b0cd64a4c4c68fd52002093c7ef8091144209a411781610482507c48292e696230c0c7e088a584b23c9a181c3031ffe3a3c588900a8607063474780eb04623fbc1e3822b20163f542eb866b16ce4a7c2d288a51b16223479383ef0f2a40048f788ad08c6247c801418d9d1e0a14075801920160fac3358c3915720c8c1408b97180e3fbc0c682f71c6a08ac630890b06052e5e2eb822f04623f5492d8fc0962308c41158fef0a923f52452c05504623fbc01883eb01de01cc3d487b323d6225c8f395af059e0f8415a8fe880cf071c033431d80321b2c42f849d28d6089c35a86ad2285063617782f7114a3c9c7e081eb06ae0b2c160828b16222e9c596829b17ba058c0c687c70f92205441292fd06392c4635986b50a9e3ffc80c842d2ae2030a452c2591f8121664528cea8dcf071c373479b809a0114230476d9cae55e482c4763909e0fea381d1f722dd071e0e38d108b57528c3f088a10dba137439885aa85231b741f041c7838e48bc1484355a9fe16ec9fe43539a5223f21a7d3bb162107561b780810f35071ea0081c7069e08c41aa8ccf10b236142fd81d51a5a01541e380eb2a9e01ca1a7c1c705221db41a9834f0e061d8c94b940118da331c23f84530c7a2a265cb8a8915a9331e1a9834f160315349788769890e0a14636476399b6071c0ea8d3b006637e41e38859280203ac3adc5d716011c0e14881c710b208643b6875b0ed21c0c9fc83ef0bd6183c8e293f90ec61db4a98941528850d560e381d5078e2164a0080eb1a360d5442c85fb0bba371410843559d8633da0e3c1c728010d462288d00852338346888b9d27fe03ac1488d6d0bb621641a883551cce331c66f940f04a2335a6b6c5db10b2096c7338cde9a23344412d82591ad93836706901b04ae361280dc29110b22e7467b93ff202f01540758a76a01b03fc0934ffd8d0e4ff249cc4f528d100ae015801f026224e27f3c6dd243503560a980d49fb7095c1288fbc9fa330cc557852128e93f264988472930301547e486db13013f261f689109303222c4c04f6f84a2096c7b74fa38e6211146434f9f808e2e427a4d16708ae461a799c89d0f325332782c3e52ac13aee0488dbf1bae044c25a412d8e6204b2326d345257d0cbe326832f09ba13148db4e9980d6113a66cc3df1f3d134e1f584d292cb35ec6688cd8832f065c1f589649d2f4a54a2f953f21893a461c6953f252939c61ef887c9ccf015401b83e516ce19046d34e65808e031272cce5904ae439a72cd04104a241825eccbd917b515de2bb89908ab7156c7364e49974a04845ed4e3f815e06644678cd086070c0c7104851861e1c0234fc05710a1186e36d869f0b5e185a1eac5f907aa186a71ec6231cc91d0e46887429c3b1124708c42d234604747a54d01a7f620f400a80171a0137f65108f6c99f710cc2168cfb232937be0d195e31695377e0d2859a99f745e408e8257211117462e485d0922b245467d4dcd803242924fcc1d513f1355e0ea8e3e804300846ab45778aee3aea305c7530c1510e60ea84389b7f239c9b64ccb8af2332a6d1c17527150446088937081bf196406f48e3808a02f40cf81d511c51c1638282ca853f083414f48c98bae23226c7d26125b52ad61068ab49b1b53ccaa6479d83ea1e7267ec1712871) (q (ReplayFast.packedGroup 6 0x1234591882710ca04f459d84eb06e62614361957d07f252941cc9007a65a2cd2361c52f16662cd426286c2a00b3fa42498b38967b2cf4801cfe916720a04800c49313812cf658b8b3b14be2ccc8d591b316793ffe20d86349fd33fa459894cb16753fa6142848113813f7e0f582f72a6e20ac43d852b17ce169a146c0cb051937861428b0314d20bc458e47bb9bc208ca074d2590f75018603080e89fab1d743648248998b39b412b8e768bcf178c2f3873119893f0600c91e28b6700d42d94fbd8ca61044a9384f52b4529360778f86939327242c0856f14991a7e1e9869e9c2f243c3b3406580c201925e7cbcf0a71261670b89849ec73cac19648d987ea24e41fd442584d60902106c6b704190b86284901f18f90836344820d05c2236447042e1884a1cec17044259ec6109415b81ae9ec707dc3c482b106d1109621282b505123ef42298f63051244dc344820d056e352470691609f7b109414480bb056a02cc9a986b3041a116415887ff1f7a4a54adf898a9f7b45449aa4425884a4d54705914f05123d8e13492bc884b4d4c34482b72b4e10940488d990482005c13482ab05620baa212d13726a61a2415895a91c1256ca170d24b1ec61ce415881d72b520ad414482e121020ac4ad48289056a4542170c689056a0ac42c782e122a256ca170c58f041a291c16f82e101be2d2c13580e7084a47d27b1c6890eae3d2416a8289056213327adc1f72a3d3d3e079879c9e93006446c4b69909e005ca3448dfaa162da216ac25f05aa237a79ad4dd2a253c9e35786b7107d3c86669919c8e831c6c3a04efb8f0a3d3a761c30f1bd53aee33591569d0712148704aa7981a017417b8aa68d435214350414382860d2c43c887510ca1e9494286c2973f4ecc5cf8c529927324c8984e5b861e08ca5e8c33f06392e0e1f7934286ab0fbc1aa4b8181ba1e749c04b7f8e162f425bec99d0f420e6a5bdc3992659019603282251a592dde2248e748113020421a8088824b04942574b73a6ca48d25b6c17103552da69e5828894f31d7ca3d87ee93b3194c324495192a21e3c4ec849309022dfca658b7692a3396c5b48e5b16da254453c8e8317021e3c4ec848909022dcc5bb865311c235ac2758b8316f615b41d58b7d1d1f1044ad14e839cb62e0453c82f716d1396e5bf878f092627625b6cb6d0f1e123c4ec4b6985062da23c7c27d0f1d2d8e318876a96bb19ac4644af5841e0972492c1f5269a2494164810d00591e3e3c7828516fe2bd42438b7295eb3a3c5b6828516fe29e474182d51cb60bbc1788b5d0d9646ac48582e9170617341458b631df611fc57a933916ed396e741828516fe1e0453c81eb06c2209c41587c310f6396c5bd85170cce13ac08c856715c22bd490a88c71706258c5be4e5b850a2dfc2978e5b08fe2dda3c7ce83050a2dfc3c08a7903d62e0417b8ebb1d860d84415887b12a2021423f8b7b16ee037499c83ab1caa2bd43c78b7c9d872dcc142848716fd3aee5b68e8f850a12345bf4e83850209f45b44e67a20e3cd26fcce9721011d0e9a9860f0e8512f600c828911be1a62197cdf9065e12f41f049f593ea27c2625cc4b04a609647de4e3f8512383632e95bc9c130a2418095ba9bf30cbcaad83e1098640720e3c1c71c7d25960e389649bdf071c6f74de5838e48ea1bbc1c706ed23fe0e388fe9b8b071c9674d8b838e43e20ecc1c703b102660e380989177071c45d458d838e16326c2c1c71e411a2e0e3868a9507071c5414249838e09226b6c1c724c5353e0e393009a77071c7b14541838e1502696c1c72b8134a60e390f29a37071ca7a4d11838e550a680c1c729b133de0e3951a82ff071c0bf4cf3838e37925a5c1c71695182e0e3860a8e0b071c3824ceb838e50ca086c1c702191c560e387148f3b071c3ce46f3838e1bca671c1c721a518ae0e3862a8847071c2114cdb838e45b22cec1c70b3933460e390ea97db071c8f24aad838e33ca4cdc1c71335150e0e385429243071c668412f838e04ba004c1c700111aae0e386aa8ed7071c3b54767838e1d9a3acc1c70eb11a9e0e386a68d1b071c34645a1838e16822cfc1c70b3d15160e385448a6f071c29b44a3838e128a087c1c7021d0e860e383a083b7071c0ed41d7838e075a0e8c1c703a11fce135948e8faf05943eb47a3942e0294593455d838e3d6a18ec31d1a9e2fca18ec48f17e5082e0e38199269a067c0044111838e02443d1820b22a208cc4e382410b820c741148065022205c42ae85428223271c2e08d3d0a020444160455d838e1e8c105915101220904a4b88f50ed6271c2e085b904660c74a0f855d0452019413993e28abb0fe42a74501838e08a42a280f5159d082e2ae892107f6082a1fbcaad17da0cc460f420b84560ad402385010fe60244105827d01e60904ab981cb07ed1fce28082551242157477f87a325022e7410780a1046a50ac9c48cdf228a48ac3f945018f462484940855d173a08ac15a86ad01221404a15938919be091c99185c1077a453c4cb927c8a03024413e80f3138e0904ab993770b82392c28083bc9243071c2ae822b0122525c15a87a304161dac37a86f10c6223d454b90f712a64bac13e953f0c1e50ac8a794cf1242071c910891927ba338a490c1c70122525c3d1876b11ea09f4378822b041618c44a9860f04f615745ce820f0142) (ReplayFast.packedGroup 6 0xf1c1ac42db93ae275205fc1af01a20932046c049109e02fc08e83a505b604340468d992b4e08b4092c5772b4902361d28125017e0124427838f05b6043469885b90b760c3c1809247011a394c29a94551bb502366cc808d096a0f246ab82c887930aac4808998811b04c4046847314690e960928049109e019a092c0bf0092213c4a48019009234c42dc82db248e0e3c08e884f017e0b2c0988fc9146a02fc05780f500320474024884f059606649a6899b0465044e5b08489081102fe08e80c305b60e3c1d280f501e60a140248b91021a2614714884f0226261c6b68fb91936048c1278fe4811b03cc04680be822734c42dd8125096a13dc96481131241043616d859305b6485c2dc92470b7e16dc90c8049109e04741c781a50346164462288b112ca11c40e98a35015e207429a801b0e36043216dc049071e1a3c08e884f242e48642dc85bf079206940d1819d05b603cc05789211bde207429a8791015e109c23b8067122d1e46997810c85b71a3c02482db03a625922aec3650f210b6e1b8868f079248646f793372a5a2db42ea410d85960b2408682db05550f2606180490d1e35ec3478049242e233407a80f30b7e48642ae8947133600b404983c8928f0124427811d16751a3e347838f1a6216ec4a38371271a4c6c5b6d3651469251e0b980f301ea02bc2ae8cc918263f5a347c049128e030c06294631a1203cc07a808f1f363dac347855c967b194c9b285369677019c119455fa7ca36249eb855e87230a1490585bf0b6e01244be945506e20f04498950c871f0fbc14a9545266e0e3c1c8800f0e0e471c2db8013078613d459e8b3b1e8a3aa4847844901de19ac61c828514252cee5b68b3b0cd609647d894470fba51c43cc8f590c3a1b741178f82967b0fbc14a800f0722004c1c785b7078613d45c6933716792e3675483eb211d2cf659e8b6d84b23eba59ec3eb1677096473f4b3984563a6259ac039006639da253d0c11df241bc253918a93574b9c27e89428b3f33dc2cf92b091f352bc4d5454391f2150a599cfe5049e3f32292c1690a4a4f32598d1f505cd0dc6024837095fb02c4048808d1c7d25fe6e09205146d227e65b89068c6f47ac3fd863727452136a0487e3001a25fa30dc89f1e4a21347f8861b085a11147fc8da915f9186e5998fbf1ff6175c335889f1e4a21347f8861b0b7217ac1f08b3108a6115c7fa8ff90c461cc4323889b0f322cd4417824f1fb92cd67fd85d70cd62cd47e9461b913e3c944268ff11a6221347f88ffb113e3c9422984570c36153a59acb350b492cce7fd85d70cd6227c792884d1fe208ac7468fd307d61694448889d166210b422984571fea3fe431186470e621cd48fd4b31909a2ccc7f8489f9d1a3fec1f580ef006219ac12c85d71f7e2d9c44f484d86f621347fd489f84563f4a426c84d1fe21104335822b1fa63a34a508f04909b3fc422083dd1661186e7fc866b085a0f1c2eb8ff508b2117c4268ff307de3fdc59d889f113622843cc8b39167a186c1f04b3d8cd6187459e8c451bf52cf633585d7022216947ee8fd3049e08ac7df4b3b8c4619ac2eb864716731cd47f7484d8cd6175c232840b108222b4746440b8c46213444e840b0ada191a59acffb07d63a32599c11d1f7e095c7f74b319f7e40647f84b23840e37d258bc1f716d92bf608e82ca922722b42328913108129f601e8037008639b252fc04503b645ba4e0cb0702f238642e9823f2691252608e82cb25f216dc2dc85bb26ca09fc119894928a208a44cc801d2b39252616592f90b721274161828504fe08cc12182dd1aae42022cec5ed0b3909c691183c50c1209c247cd4e705ee2e322a1d4d517a914fe2408a8889d30cfc19882f717f50dd60b58a7c829305241778dea83371acc9cd414985de14fc0a4858f251a4d4c4ca88f10166476c0d782e9056e37420a4c1490a7e171c0cd42e3889e0b020cdc2ef2b5209dc27493231469052600c853f05de05241ba82e30336544417242e3833a02d405788cf1241066e177853f0292000c11582c305821ce439d819b03ae0b8c345437585de14fc0a4801900060a742a1837511f20b744a489618e721cec0eb49498456483496c8d0091f314fc00c82ef02920a742a1837503ea543c175437583ea253415b83748a87067405a80af26c6233c2a14149803207d4acd874526a61abca37814905d60ba415b81af1a9202d46c54149803205249c244c7844a131a29fc2ef2b5223e44a4858f12c214fc144496185de56a447c827d2b7d252617795a911f231b4243854c91f30bbcad4828525e21e1c9b347d18af22b022abc163046e252225dd36f0fa10dce2ab8b1714be0dcc25d8b351b8e2cca2abd533092623e225dc5571646123c25d8285138123e61418b388aaf0dcc47c89c112c22c5c52f82f70a56124c275848116722cc41d595a30aae2cec57e45578756194c36a8db1130e2f9c2ab878703ad2cee47c89c112c22c5c1b98a5f25a6209c45982f70a5613ac09e861f274e1374599496185062ce480088f986e60a1459c877914be2614a528281162e000c7ef437391f2297c1b982ef1fd22ce459d9003162e25842468827164626144328b3d06122bf41fc83990756401a59ed00513820dcc59d86c38df2019a1b9cfe9167223e424989c120062c5c52f8fe916722cf457e82f112c2))) (q (ReplayFast.packedGroup 6 0x1244372456b8ad640ac80a84c1204115ae4ed84db237112866f282c888d71fbc0c7c75f263501e62b58285031e0d642b384a102e6237403c950b0cb611ac4b5895f0b06256a32dc1f50012159cacc8285170214cc64240798ace168c0c7856b094223740b981f52b320d6447f875f0cb6332403c88e7095214cc54e8cad0fa1239e0fa835901ba23fc2b38d8519c523760b9835911fe07d406e8d0b021e237489b950a91bb13fc8d68078894315ac14284a10afe1214ae644a18ad60a141b984a10af650922b5c35918f6194c470856b091e12243e8cc3d0af230ca2b5c56b0afa121450f456b945a15e4511418f8ad60a140c78485091a264a2b5c18f090a123c51385691445063e0c78c370ad230ca0c7c489090e15ac50c828518b5056e43c88770f861f240ad81b7031d0fce06e83ab26164c241f98d092a211cf62ac8ac724a61cf45578559091a2b1a39ec559158e237439e8ac90ab22b1c4738aa10fa20dcc692882b10f625bc56048e78ab20a04a1147d18fa21a5c0a4873d15921564001839b05022a8460e8d1d1c521af4a528ac28fa323dc00187d103ea03749348aa3016a02bc48789248fa31564714473d91ce1acc4a4828106e62a8419e89490fa22a4c38d87850e7a159c95d850900ce1c024a4c55928451f463e888e78d6605243c2855911ee2b049c48aa11fb22b142b484eb133a1c54a1148dd892626a23e8c373158215ec2ac8ac711ee0cdc24989a90e2a25644ce92bb15411eee3c4935f26d61cfa2afc24b06051566141855f05de15645508ac116fa1eec5658579067e4aea3ddc55f05de15645be8ac11542052496f83728abf0a144d48481157e194c4708aa10f76157c27547bb873626742ac8285135212044ec8abe8abf1f445654559850a26a42478aae8743055430d429583520e6c1d0800505060a540d483f9298e38da1d0c11d0742013497b89491b910e860d482950a7604741d082ca872301346e2429584fe1eeca0f822b071e06a414a835903fe0e4498c926d27b6161214ac2950f0e1d5c729827f0f76507c1158283071e006414281a907360014553855907161ffca4380e124fe16122acd2f9107a34c400a8585048a149e45382ca852b0a0c1c78285035249ac553839b000906a60d4870125ee5644698957d297a047414a915104fa1564a11429583525644a71811d046655f4a5e941f1ae209dc0d4959129c60474119941f0e02213c00a8d312a221734120908083530a5408e808d071e08cca9881a9122e52f4293855f0b6e0e2c16588dd146a3cac47380251aee1c3a473c91519de08a40fa94ac91bb11dc2388b29012e24522afc11d25f20b2a0d4c2952a620474119852f071e02342f592f7109e1ab45b48013002a237429381a92ba6181c84041a9aa621ab446e86f50de21acc3b581a924aa239c71485598ab22f340a98c4a83534ca4a118a3508ee11c40e681c519d651ec2af81a906e62f9c0918b328a4f09f42934295aa5e0a5438382ca987351c47aa4c1382463ee25fdc0912921156e66282590ab52f560128091146d14fe29f89f0971b12344f74b6da6be0adc9534b3d80d20f02267c4cf07252a2600c8fc8807729f401d8ea300623cfa522d22112a5275e2f586891e9127562758c0a87430e841fa808d109e04744ea87bb2102005413a88e093ab4bdc2f5811d29150e8672986f904620fd4046884f21020054ace83a1114d261e3fa88150aad0f061e0852f07892436365890c8e07391c38186ee8e1b31ecad1870c93032a2423f8c6c8fdb0f9401b85e10fda47ac41c888d070219042d242098f0a4c647ea82092781259629d8004928f3de42008d7486bf1ddc1af8d50925b006495b80910332067c669802d1bae09ac0ed4901a08e249c22b8d989123270c09194449103104ca40487381424caa03ec7fb23d60b3c03e800d04392106496880d84ae48da3c8c3ed1301001e0ac86df059e0bec40688110ff61ec40038d5c8d43176436e86a11fcd09963ea87f904c91d6e2498b2a8d8306bc96183728c4f2f4c24694b08c27124c630443b891a123c6f8440d85be0b42205c9c3067a2812147c53b036731f400240fda0462aba066c40b108100160028ee28117136c0d94005a2a60014855822b20b2095c89740058116452c2fd866d01e222547c28839000a44f40668626800b47f41b880051e05022e311808a81e300c42eb83eb0875022e2fd80551e1a19b444a87b101164ebc7c2408b843208cc21985fb0cda225441c8627227a175c3358891113a191c8fe808b0066186c6e182bf1c9d022e10c8233086617ec309866d112a20e4313913d009e175c3358891113a191c3d886b104be223478687e700aa08045b3807501d603c409e824b0c3603f403d808b018253c486f845711ea503c66f8e4e81fb2124360836f0f26103414780fd1a4e4e92309c36f0bae17ec100861311011d464428d58800b0fe4002823320b209f4034941f04b23e1407a80f3049e437c048817d04821d4413840058eb63e141fd91531dc60f1c8fe828501d60a0411590ab0bf6175c335866d16ce223400280330ff6186c1598dc3057e441472791550e8a44bcab3833118591d6e8a98ee3078e03ac018822b0eb642aa347d13f10e644ea241c483159916fe0218e888793010401f8dca83534d340d443a5878e0e9459e8a44874b) (q (ReplayFast.packedGroup 6 0x2a542b480b9128a317a072c77b03da169c2b3807912d6124c2408c631892477c20880e501c24e34a0d8945073202ec753802d0956316221ac4350d3d110e22184e29527123c24689b28b3b1d7c3a9859c951b249c308904694e3413412c93d8948f11247c5417b84b63d7a087c1d1021e05ea513cdb51afd2876297870085af0b5c4c24967a176458c83489671de50efe56c8004877b0ef41df85c32951276e542848d18d90a1e14389c493b3217c14d9407044e47443918e2293932c44990498fa67238041d5898f11fd06d617b813d036a187c53893c92bca23f24d5c2f519052676571863f15cd16c67d08e871f763e2c7af85b11ce125de4d9863f136d12ee0b184ba90d734644359314927b104470041938b0202940c9488b811a0fd2386c0191c2d12c63598b72824b0c3c0c78019034a067c09284b1015e02cc04985a112ee13fc38644b1831e067c00c8199057a082c1fc934d1336222c03384b116b62852258c12502160064105818f07f231f411881a5096225dca539295208d049615e80670462222c0c78019127a049410583f8824b0af4118822d034a02cc04980912836049249ecc7d127a00641058a1504aa411a49ec0b318f5222e445828504960114157818f003206940cc82bd045a394c9b2827f1bae24f400e80b301263e6c092470d87f21c3249ec019008a082c377488b831e0c3c56c828504960abc0cc827f1bae411a0c7c18f061e14d2400c78d0a75063e022818f00322074059808d1c5e381a0c7ce07033224846ab80451002067c0e8810b01c60af4116852f003224c403082af11f6375c11881a529ba222c1b885c322ba063c959488b8a5e0f1c27a842d003253741b8838719460c2c144866320623a74ad28aeb111630d424083f6911700d4a3887f690030664490819f03a2006440085070eaa1d943cf830b24cd20060cf85a10ffb006410547d980120f022f9c231210114f62498c6280fb0f74220956080b724f4445947880730a0c1158b9d04fe08c42e387d90072016a039c2971ce5016e039821504260e5410a85cf0cc60f1c591805b1cde39dc2eb85a5111a1fec03e87fd1d0d01f615a8d971ce6367c73f405b878e17cc2eb805b0a7a1f9c03e815305ea0bc41f083030e6630ba03ec5d7253a00cc1f0807d060514f67af8f551e3e1b74399815315e1016e1e38215056a200429e8f551e3e054c02d8a5a90033d44791815300664a722f9c2bf0566175c2f987fd1eaa0a5c7b947fd8dba1ccc03e8c2f09d20bc442f8bc88be73d7c337853d859e1f9a03ec6dd0e662bc2039c2150b9e00643318e851eba384402a8f95245e0f1c5918e5300e63ddc17382cf00fa0afc7dd873317922e64546407d9f2a3a1479882c902a6016c92788a724622704122407385660ad47988fbb02a600cc2ef873300ea1eb444e86472462188ca2f8fac80b72a3c3e686b880731f642e38215042608c413f8b9d04560a0c1428e41133a016c01c803100aa03bc1f580730f5247ac8f382cd13e100e6331807d0a7a096c1818ef900720ad46cb8ecb1de20b3c3fe8d151dda20045c187bd0be63bca30bd54b160d14f615f825b1df101f62fd86dd0bb2185c446807d0a7a0acc12d8eca8a7b176430b889311421a5c16489a9080a176430b888d1092112412d82531de23afc349811528be12d4777853d27d126a612d83028c6f01f4446861680b7016c12d8ef680b708c45ce8449052a0a0c115827f0b8e1f644ce8e41050a03bc02d89f0855b03fc167863680b7394c10982ad0a1a0b9c4ca82eb05360f4c0e181d304b649bc6d695cb22f2397c02d9170933b267412d90be933b39047298215042626744d4825b218126a615a82e7135203bc12d8eb693530a144f8499d9ca61a5c4978ae50dba198c30e88950f62096c75b828501de294c50780770e62056495d47d9845608c43ec825b1325256e858895b1dd1264e853913301e23b6a4adc0f122b51f662e7827f0462256c7c485d71cea08ac7a985c7042a2e74331922f078e2c8c2d2888d0fb23e044afd45f24591f663ca85cf040217ec2eb836f115a1f647bf86730d4a1ae40028f8b0f2219dc30d82b31ee1256e31186251f02517c7b045cfa23a08c472085c70b9d23c64ca88f08b9f256c05982310b9e011c142824b00322e7410a837108ae394c9b28d492b4e4c6ca8689930a122b648d38d9712bd264e00c87ff042a08c429f80050d4a2ce429d87970d221ae4283895f95360b224adc2830b8e011c14280bd012637040618acf07a610b46ea9205173a08ac22b8e5326ca4e641968b0712b6257c1e383ef16a243ba4afc5ef008e0e52489cedb2256435c489913292b708c4142931716a244c48c091650a7d244e48991288fa35634af0410d88ae04321e9c6531f8102261e980888297052ca75402b802e00aa24bc0371e09009e0138496813718ac04d46cd8b6e1f422e8c6cd0ba1256600a8bd492933d9c4d54425812a10922d9c0430b650a9601282a491ef07ac5d346e5839a1b92010c01f0041111e1f68446882f006420b4099838202622f2c36d0bc91dbe009876e91cf353c0e848ddaa724fb242ec019148d134e01884d285730a6c15c4497803a125a345c68b1add1f462e1947c86ef074c1bb46e5838234ea176c2ed2299196e14d82e48c27184c50e45838ed61ae2248c9c910ba) (ReplayFast.packedGroup 6 0x97c06d8dbf1c25036e61185670b16162458d8e5d2575036614080d901b6079422a951106be10be217904e86bf162c2c485512b0e1424ab78e2681b32b741408c2303d61e3c49e8c8f01b2162c2c48b47196623bc11e8bef10461fd49a7823527a103661408c230f1e24f464780d7003203649868b4717a62fbc5f589871045079600c80d9050213546118b4715ba4b8c0f288751966561c40a835e89ab2b742848e270d92138c26a879b1b19138e0ab8155061e3b9226ace9502b20c3c30d435d8e3249d206dc0190b460364140835c81b307d407b893701b2036c9a6435d8ace2d1c2c08cb303cb308c3c7825f15ba006438a8cb105ee07946a38bee83cb308c3c181e509ce0ccca2c805906ba34340378cab1046159c3fa84d5189e137c6478169296e1e3a26fc3ab08224e3226ac48f08fa28f464784b1800633fa1afc2ef18460bdc8278cb1244656541458d1f17dd0c6e18891e8828f14240f68e271cba14a462784b10d2e0c6c65980190b4613240b48fb905020fec07b8c230712240c19f814706be32aa264d5d30c9112c638086c700ce19240b4431b8d6657a20c2c4d504be1e3c51e8add03d2137c61184b1168e0524ad8831b248632940c28cb089632b742648bef096249b491344c989aa137c611833d099220ac3e5825f0f1e28f405287d720e21204655806f2622323a26fc27b09ab254426a8c232b5204849518e93168e2fbc0e08a3d046e032c19b80a5130e12049c887c7191e32ac8388d1300dd13561ab828915ba000c8d58cb105ee1df40f5895106c2208c3fa8dfb000a14ec29a94a51c8e172c64744c995ba23dc8d58cb08963478456e81211846072c2e68cb105ee1df40bc817505360c04263844f24da0b0465281190a360d4a217cadd05de1e3c1408c2305ee32c425884c9085e2d1a264cadd05ee32c40f582ef13b205245f78cb3066208dc11e88230fea205413092cd04320a2c42b44b195ba0a0461182f7196207ac3c782ef037210bc5a389d902922fbc6598331046e1c2c9df823c885f0a046118add03d61e3c8d58cb3047a20ac411887b102a4f7c5f7926d1cba25ea0f7c1ef01d60d5c177904f15ba0bdc658828906371b2c10f91f11b76215c0e9828b05362fbc19883bd235623ac6598235063608f21decdcf05a90d1ea3890b284133cf461c8f9482bb13d41de412daa564edc1a08a9482533ae435987850252285463d858f0e820a24991865f2796088c110822f041104a6094858f096104a69b9835880df0f2c9948283181e0f2c60b806f052a04a4619812d2a8231c2096c06f025a390463b412d825a0bdc39e412d8796288c0f7806f052a04a46198d03104e4f9c39e406f89c61cf41878c7706022eac1858c0f05de0f2c51181e91a06209c403918f0516208c40a87f5027a0d1c06587a500de0dcc808855702ca2f8ca9f8c7280df060439e830f18ee0c045d5830b181e0bbc1e58a2303d2340c4138807231e04f4415887b11661f0c35f877d0a56057437485a71b6623f403785d902590f661d583cc87970f2c142812918660f6486383cd91160fe21e5c28518ea0f341b98281181e349441388b30e7a0f2c63b82f70ef210ba1ecc3cd06e60a1463a83cb18ee1de439e8281181e0bdc692882711660f64217cc710cd64e0a1ecc28518ea0f341b9812918660a046078d2510461fd4795878f07b231e4217934f2186319a217c78f046a08dc94c8be287b30a1463a83cd06e60a046078d25105621ec39e83cb05a631da1e6c3cb18ee0a04607873d050a31d40948c3312e63ee4042938118e202bc05a881d131d0f2e0948c33050a3ee41e59381016a0f3403386f90ec50f360948c33270207d406e8281181e1cf41428c7512e606a41fd83f50a1214bc1cc83af18e24d8c2f48bab05e2219c99643cb8502303c1428129186631d41b990111a4a209c432830f03520fec1fa85090a5e0e6495d8c71265a2eac8d58be6825304a42468c7482530a147414095812a027423c40f981f23dbc7cb412786ce075a07ccf6f1bed00363f28d9300821efc093800d0252135426f900d0f660dec07c83cb07c601d478b43cb879601d41e68eaa87970dec71583cb07ca0f3615a8ed287970ad489040f98fca364c02087bf024e03e4006812909922a8480687b306f60f641e583cd0e9624e475483e5211d0f3602080751d5e3ab475485db27ee51a449c84e71d4a17e41d487951062374cab543cb8f661efc0948041201a2a84093800d07b203e426482b5154651a449c84e7079601d476b8ed51d9a176c9fb85f9085e3b3a1e5c3cd07963b5a1e6c3cd07ca4462551ced11a6a447a1ecc4c909be010408c866f07b23fac69a8f1087b301041bd84b309ce13d41ec80751e363c6478485db2aa617e4787842f87521e54418842f2ad52a8626d8128909b178c0aa884d09492a7601b927093ab049495b496b8b0e0294963419383c625ec9288192928b15b4447482d8246056a182c77303c20b4c29583048d3f0bdc60c453d947e26b417b8a0689c709fc4a8418f831e524c29d40e589c6287c1408c0b05ee14ac07244e38a56138c60582f701cb1b6407289d489c70a0c29e40e598a62e7c2718a1f18ca2af460592d30a56209c415886510f603946738c5e89c731946298abd09c621fc41692d30502302a271c28503da1dec28f85a700f2)))) (q (q (ReplayFast.packedGroup 6 0x29d49b28e5311c20d340658c0b04922c5445e9407180a2dfc5e5922b06e909261428a01032649145e58c0505723a3a0f9c0fd050a2fcc3298a85256a2f2c1428a0118122384605870b067224a462840fd950a0bbc0f9829b05d20bdc07e836b116e12041248ab081fb0ba454282ef03e649b417b829b098e1e6c14280fd15723bf406e863f2aca2af4209935885d32a1417781f30536131c936879b05d20a1463084f301ba5594a2f8d9b0c7e3192174c29b0c264ec4124c6531ca60ae499982e883e71e6c53a8887150a0bbc0f982f717ba09241b586132762122406586531c6e4d94470922b0dda4f0c632882318ba18e44c388bd164d09261428c6109e64eb412493c318b9092606e8e5519fe1d943ab875f0006265412488bd18ca488c596828b12d907ce3cd81f315762a443d2828501fa1e3c77e8abd000633fc45c47a595761e6c0f9836b116e12242408e3715624d9445c88bd14b2314463e92dd14b91e6e13e836b092609fca62478f85ee0a1455c827d102e29d23c1d26b17e518de2fd86368ec72f44363418b831618723a5c86100091d0613f941e8e2b3e548bc8ef7086a45c2178cc1f17720bc456b4711952622da379c48f17191ba638892e6877f14d41df46c7975e43b2161c2c32ba20b02347c08d22ed193632683028d073e6439e808317fa2d14333c079257518162908c888b9712d41974583a686019a2a0c541059115fea338ca88afb51a41588cd4826b2bbc2908cb2820b04d445f81050a6900a614080288533040c14c457588ae377a2b6c8bf295a52322abd2790b0515461e6920a8a5352f44eb8e6289db229c379811089c7493c11444d5859a0be2264c5d71c0512c61428b55067a30b2250c4d700dd11f635186e3108105761f7815c88d709f4a0f442f83ae18142b14065925a019411943c984da346a1cec63321090d7e35c85c90d0a1a246aa434b960a18121a0cd970d721a0c28142d3809203020f7ce8b1af9079682389c7124d0756823940f124d06ee12b8ea2837317242098dfe836f007411f8dcc832b0064024898c830b3f6c181416b812653c20a3c68f0c3504ee1e48fc2822f045c99041378a6a036e00c881c81b3365c29a88a705e502a65a5874480570bfc250402980520364520863f004500a62498023804632cc0548b47005628f4052802918461f5c65587191ac204da06cc3111bd500a609b8311004637ac6594023826e02a45a3802b147a02943948775068605a424780db189e308c18d8add01b2329401193cf027e06e40dd8163195600a44618bee826f02a45a3802b147a029465881370e520d0c56e8e2705a61604244848f073a064c0118877257605a40378c4f19562fbc0dc81b702be06ec3e48c230052065409d830b11ba4cbc08c8a27070e537209bccb315ba32c40158a3d1c4e123c6278137184635ac144816925fe329209bc77b01522d1c0158a3d06160614951827b177a07044a8834b027a032c244924500de32ac689816882374c4403740d99c4e0c6c72e40a9805628f40ea8cb30152308c0b48489091e01bc6278add02d60364652814709d6159c09b40d9805628f42478c4f091201bc0b480a918460754659813f0a2e03640b58667023213ac2b3856d1a92046c655416b8056308c0f78a3c81b300ac51e87c10f86218c43c80d9128a32aa054c02b147a02a42478c4e815309ec0158a3d091201bc0b481d515ba051c9c48add19661dd40158a3d03e22544065834d196207942b3858b0b4e32ac43a830b015213343d2816b17de04848e88bbd051620148c741e5803207dc185959b251a13343ab914683ab4ee40158a3d091e313c0a48add02d2308c1449243028e209c432802b147a4bfc9e58ca5073235ac9968cb123562ef20dfc6b31df504ee56e8cb1005628f4713819305a62fbc43c81210f862ef440582f519060a2c66341378ada137c6554029805628f4244802900de104465540db99661dd40158a3d0682036c415919a81b7160443d92e3005628f42478c4f02d200642648e5c81b321e40158a3d03e24c442088951069a032c3e7815f1a2632cc4bd888f168e159c23584df271a13b465240a995ba04dc09e813f177a3294911901f0756497ca1a858b09bd00ae140842f184602a41e38add01d6490c41387c3100e22cc0158cb31d8632c471381b5177a0c040c2402b81b200ac0378add067e15f40a38d0c81b3036406d8b47005601bc09d8e5d125504ee5a3802b00de15fcacf802b01520fcc7dc40d981b2036e1408c2281b30d5c21740a9989e00ac242806e80570a04611878f01520364015814925364cf49218bef127e323a015c0d903ea02e4054858b126e1e3c56e8c2303d60064659823d10461fd406d8bef296e00ac0998c8f1262046e208846a81b7162c71c40d981522b7461181eb168e0364659823d105621ec08d897a81b3308c5a3833d01521e3c38c858927322fac41187f50962323ca5b847d17de313c06c80da82372b7472e852901b2313a054cc2315ba006465581e5168e0cf4054856f2576397471385290e2a313a054ccab168e0594611878f15ba07ac1a689891966333c11e886b0aea02a441588230f961fd412992d5269e046c0ea813b01a606fa0f2c1e5017207d46558c230f1e49a471c8c8f12ae2fba0f2cc2315ba159c2c78cb3067e051c95d40db8f1e) (q (ReplayFast.packedGroup 6 0x35683485a320d503368378007010241a4750830305961e44056c22f2065020675080811e7a0234216845708a641ac06683ef015a001a066c00701023cf4046845720d603341818ed920de137439881cf1d420fac62940cd81023cf4046845720d6114c21680491d42001c1f580ad06aa0fbc5c1906720de073c2618392815b19ac2eb906520c633c406688ac8103001c75080f1206619ac1f580a1297e0204056845120ca212c8318ec50c1a0fbc98c8069278a09a411784f927b60ae411440ad8142020422f80071d4203c4819808994424202040c38f01423a84a5f800720c600c42eb947280eb4b5c0d7830320d613440aa8a62800f001c42080810092022400382331dee42fc02a906d0bc601d401a80530fee0dc46cc8bfb29320f0c919845703020c0c3ed87e3230e35248f587b100221fbc8be830b0512097c722917102ba460c8bb89108113020403a800700a6022402487f71b322fec048826908ae10a4120878f162e0a22044c00710810206003808080eb001c03a8081a2ce020c220879a80eb01d4003827f0fee014c420842917f501d677b827f00ea188c312917928be43c203ac05300e2001c83685e30cc600d43fb884117f65264048959d188a060491994bd05a616e43ef8457113a461c323873123160adc6cb8303002245f2038ce1d06e233ea003c039015a17bc03a8f9500e20acc00394ff07de094c38a8e9721e1001e03882bf23160acc8898ef7045642fc1189133230645dc003407180a63bdc11590bf00ea3e54077823122660c0c03887a90f2a0ab488982b5231602048be808923061c049004089815a1a9425991711cbe33b203ac0ad1dee014c11590bf00aa0dc4118913304960c0c0a9803301aa0a2423a8a35192e115c03a8169230e1ea426e8089231503560568ef7046244cc029824b0606054c027801901aa13340fb875701fe0b4c22b94450e22566c8a340ff8166211206ac0ad1dee014c11590bf00aa08041b89179046244cc125830302a600cca1594f100f610fc1ab836f1dee08c4899815300661ea43d78793101e040407f82f922fa444c1668138815b459c1189133010608ac77b84410bc2014c85f8055088630947ca81530abd0226029824b06060ad41159113055a42fa040c5df1dee132c080808122ce08c404180d52265020608e8697010208c408f40818dda00cc26581010cea054c09587b90f7a22ac460918708a248bc22b917907de3e54044917080a70c4c77b8053085a02040248cfb088a461c0468351109e45f48c585df015a0c0c033811fa26638cc4a540ad80a610b41898081011a460c0248445230e213c2ba81a5129a151c6c68ad88103014c70e831280a70c4c0408053015a48ba029c08100a63e541898ef7011a1cf48c181590dd902b61e383130102014c7ca8ef701d6114c22b9179230e08c4899822b0b1a42fc18180710f521e5433f917107de168c8c1408180a63e5407a80f301020c0c3fb829908721a0ca564081a0da178c1898ef7006a012407987f7012212943f187b101020f1c8bb8e5f0d1e38c49a18453230e462c0b08a6b02ba45f2040cef701d601dc4798153217e08bc89940538142210411891331dee00c407583df0606094c878822b217e09f4100805500e2517c3d487ad22f221243da836f0c461664040840f015a014c3c9846708d205940c1811f02f225421efc3df01423caca8887a521e208c48998f2b2a2208ac159827d217e444c1728327059e2a0411b8a6e8f4b0acc13e868b10a90f7e18980a1046244cc2f78ef702a60564181918329fe0fbc129871521e20acc74b43139dee459c1ef844106261e6e80c906c8627459c1ef85e1088203ac1158e05217d0a668368ef7006a01142f1823304d2503c18992330f1e1f6c88984290ff60a6445f917c8f1f41b42f18841012201146698ef700a21e3c0758e0f01061634347478f8122011466992b7033e06644cd83c28ddb08c48994683824a210233ccc1f09022842325c78b00323374338463191d2283a279cb0728d60c5a190c78b24d60d6207dc3210d19014e02980fb0f25131e00c8f9b26362b3a1e1d2b7024a08ca18cc19f00c90b9e0928d3c85c70fb40aa929c84cb1fb42da40fd84d23852047c2e9150a0bbc53a851b0c9618c434193d50292023c27980fd059a2a7c58a81e1179608dc0b1826505160c6440c881b10ca1fe4131934f043219e47238ea71805099611b9223098e300c09f80d717fe05e40658a010006542c98c83c30c120b9a0bcc34d04c9035e1a680d7296e1fe43ea408f8d064f5454282ef05364a9c26381cb02f205d404782e28d0718fc28dc1f3298913cea588149245505fe401954a811f0bbc542808f056608ac172408f950a0bbc27995310a36011449080f501e6023c48d8199020e47fc478802d0eca1b4c1128907113e33fc32d817e8a37146c840463181fa302228dc2ef09e60ba4542945f0a363cac31881f50d0616e438782448d075324a7f8f991c6d18c6a2f86e70d1a16e4318829b280e53fca648b2f0d05146e07980f502fa227c21c44f385d207cc1444375889e0acc263436b842a0acca5942e9950a09f4177821f10be07cc07e93230639092628f895083e703f41428a0103e6122471b41f383e60a1454282ef01fa30245008a9f180607a428d813f110e12045ff827f0ca6) (ReplayFast.packedGroup 6 0x846714898505ae304c18141f9a1023cac0fc4179a1023cac0bc81f984fa019c9ed945f05620cac3af863c82f30a042ad95111e561a2c142884107d6019c15e82b1165e0c0c77e8b37276d01d603a846b060201d423581f904fa05e46ca93c526320a6c9ed82e10a7616120bcc27d03f2544403a846b240e3cac140868b04220e4c2f586b923c205e403a846b1e560a040fc827d04220fbca88868b072617ac0348943129209c41ef8a9a84230fec29a83ab08f6445c35141f9aa2201d423585cd04fa07e40bc93c483f35444795868b00ea1834140846b0b9a46ac583800704fa2a1c36c82cd00d203ac1e381f907f6214400782b7238e289c10887e30fc21ec4407807705f63b6a0fcc3c102f34f6c84040759e5608bc0bc828100ea0f5ca88868b00320fd41fc839303f214d41e894a51c02495434394f887a30a144c086a283f35444795868b045e01d41fa83f907260f1c0bc80eb003252246f581f90de21bd4351831305f20d0c003800f04fa42042ad8a8310a61c3c181407582f208bca888f2b0d160a14075801900ea52240fc93b72a562e8c5fa41f9aba6542a03ad5111e561a2c075807524d209540fc811f07a101d61428075276d05e611783d72a223cac34582850032481c92a8179276e0ffc03ac07506860cf454a8e932a5501d60758f931cbe01d21ffc285276e522454391ab0b9a54ac145812d152a397c4b68bd882f30f1c11783d72a223cac34580eb07ea0fe40bc829b05be0e4c15b91c707fe1b64a448deb160e001c7c9800f060639844298eec87ff5444795868b072605e400c920724aa50d41efc29d1e5600643b08e930006258438c89950d46158c88b8419071200b21e8cf9307a236821ebc22f07be0f5c1ff86b512f201d46d743ff8be20f7ea888f2b0d1617ac1c985eb00cd0f5ea888f2b0d160fd42f58067071d0e7e79580cf0d723624001896108bd0e4ea0b82ca871f0fd41c58387109e37221b7d39b0a750d564ad8f8a81e33df476e90a901e24502189c2f105f204d6189828508fe008c09a92de86270a1423f8c2c831b2e8c0039051050a0bbcae78e1f085a37ac1e382070456085410982f90246063415f82b30e02245c884911107de0e5c301856c85f3378423f82f1163229848d98b3e85cb574c31e40739e56081c142807318da085408f8981090e03749c0854d07fe272470c8543066e0ae6335800680e70bbca88828500e608ac1728e470cb6023c1598c570a72122c313934a838f08ac286844e80e701cc1779511040e09f411582150426242417582e51c8e196c28685c10eaa1d9415982b51a7e122c58382b9038e445a15cc797228e572c2158ad907de3da20e3c41f2a1501ce140804184620dec11581c7078e0ae403980412272096c3358e75092e3d4a039c37b25de03ac2f0825b1eba38147424041846208ac0e383c705720be4020825b1cdd0106118822b038e0f1c15c82f900820afc15985db06f6110412d80730b61010612d807d008239aa17cc03700fa176c1bd80eb088221f4375883302a61e6418982bf05f21b749ce431384b63c7a17cc25b0b610ae61bd80eb06264c9c0c185db0572152437582ad02a61b740c682bf21810ae675b8e77007b00f403e42ad8bb621f4a1d8832838f08ac118837b2a220a140e380830626176c156808f1c4219ac71a42ad9db63dec22190a6838f08c4a8881c7245a0a641568d8f011e37a4a5842ad86f64aaa14ccf2b2a221a2a0e3c27d06f63caca88945f1f3211740e3837303ea35bc15988e6838f1174142833d29c9061e4c98f7a83073dec115899282f3488c3f58534825f07d405c93391e5604ba0aec413292904e64298302825701140e388cf17d904a69a6945c80fb19ac03e411f850a276a07bc0190646390c07b40ff850a0cfc19880ff10be2fe2080cd3d0b1a02bc10583cc81ff0a1419f8c1481ab01a430683c0819b01e45cf8745019a035478386b318fa09647c840d5973e1d1405b934308b21acc63e80eb1e0e411c5108966819b003c83580d500f2118406680b9173e3c1c3a240cd801e41ac03c845901aa033429d812901fe10443638579073d03fe7a38b48819b2e7c89b800711c219ac50a8411237502b63ad89be80eb0a04047400f810241a475083e900ea419c056800701fe003c3358075015a0204750845708a23cf4a5f906501e2212c819952520c501d6056808120d23a8406680750606013438394ff021657442dd92a1000e13f41f68101192a3632080d06f025641aa03ac08120d202b403a906f09ae3a840aa83e9156501d604090691d42055400c85eb0d0e153c03a906b06a252fc1f489a7050a525477e40758bd6153c08c808120d23a842b38074819b02b409c8303023e01249a19063000e02048348ea102720c0c0aa80cd20d60f5c056906f0e8a040209cd063000e0334835808120d23a841eb80ad2ba241bc095c745099d047e79e9063000e0334835808120d23a841eb80ad023213440c381af164d04063988abc819b02048348ea107ae0d4483280cd08ae3cf4a5f866b109503361a89065015a02048348707266e54bc1818f3d20de10f425040ad819a001c2eb83c7010241a475094bf0cd602b4829815917be5032056c007019a3cf475080f101590336003808120d219ac07f8da908ae03340d2857526fa3fb471340ff8102))) (q (ReplayFast.packedGroup 6 0xc7629a8004861314bc9b442fb8e02245c1f7950a851711fc83a85211f89087603c8fd080cb324434f8acc80873cbc12c8fcc807f18fc0cd401180223a8411880651dd6001c0418043245200fc0088ea104560afc8b440659db6001c15c803f1d96004475085d700ca3be436e822b0c6e3ada032c06522ee0ae40038edb1de61b8c30e8897102600fc76580111d4208ac75b82cf057e289c17d419b81ca066a032c00700223a840278edb007e3b2c5c18eed14e622348f5828b00bf0b3c02f821c807f004475082b3007d010e0088ea100fa0a2a01fc0111d420ad477c82311db6001c36e803f231a004475082b51df208c476d80070dba00fc027866b0bae0c0c00c80430c2a22344498795114210147788693022a019408e86a51dda4a8425a84e707460ea4232805128ca3bba032cedb000e3be436e83031de6289c3808ade80873b6c00386dd0bae16bc2fc85fb1dda3adc9ce8893114210147948ef112ba3bca01fc0070cd60c0c7758083245211045dd85af103d0046008820f0ab500469328043007e019418480070cd617740248d9929322fec2e3837113aa10b422b94bd03023bbc1818ef50c46179c77c85eb1b2e0044778403f80ca0c240039265008619ac107855b009202446cc8bfb06e2275411784570606352475b803f02c2325ca38431984221952170c289162e503a032c30924ca010c10782e122a2156c14480491b322feca0781f708ae10a40328b1685c33b6c107830924ca010c119915114423bbc2198259052a39dc22b804917f63bd4214831905c10c269328043000e19ac10780190ab603cc0248309045e3adc13e8b3b281e0af415883031bae00fc0e5880328e2534c5c19176861303d40488049041e3b6c13e8233138e503c2e08d67266205c477a8b910b1a0b82021ceeb0086001c6b1872110750c1633587df1e661f72171c28101ea023c1fc916f08d60b742d042e1800e0c0c01f84a50fba1e642d5844b1df23bac024800714e63bb45c185a31de50a2e1158eb684c700cc171423d816607ec2d041f384b63a120f4c25b04ae3a042e78eaa83931164620846081cb00e407240d384c2098c06580d30bea51b2072c64b05c208f407281e9067e4d9413f864b06ae07cc00381c904663b6c4c59053288e517ca0787db2256501c3ca88ad1a6d072607281e9067e001c050823d0c960d5c0f9877706b620943f8827f0cc608bc0928303060a08d4214825d05160ac43229019007e129c0e4830928e21cc422b90bc860b198c74e9031006651c4007807d1cb107260f486630392156211ec64b03d20d5c0f980e50eee0cfc1ad88250fe20a14182822f063a08d411e80a1018648145fd825d085a00bc80c83098cc60d1c003423d81ca09fc18e945f046a0c14117864b03d20d5c0f98777067e0d6c41287f1105621ec3318309047a0972184c28516b2394422f8567064202941844321934e14ac4f1431da1020c14117828503d2039419f8663018610b40038e9d2062125c72c933f001d0c261a789e2860b192c0f4835703e6262c32581e906ae07cc072833f04fe517c351912b08660c72170c53b290503962e3864b18ca039455e41e985c20a0c0f48bfd0c8a302a0f4c2e1050607a458a8c0b0c96302401c830906022e4c1828a9e861307a417082830c9607cc01c830919ca10b418ec2851316414c5fd851286130b8414181e9050a343c672864b03e6198c7bd8039045e3cf411ec55b006a08220f4c2830c9607cc01c81e90d461474703892683d30b841418c0b047a0a1450081e909122ff472986530c9630240f98019290e02ec3ff8b931bda30020f4c1e9153d0b8614182850f0e1e0a11ec283050a0c720e4c19b06420724322819b06ae07cc0f5823d104e22cc61d8ba10d7e1bdc61941c983d6072419f864503fe199a166c039046507260cd823d104a22a441187f504fe0c24365892f2a5e0b6410c869703360cfc3bb82850c8a284c5b5867b0e9e01e439b419b859a07240f6802315721484002840103363ea4631419b859a2ae40cd82e11656008c3ba943f25ea0cec09e8e4885c34e240e4419b859a07b40118ab90a4200140e486050af2066c63142cd80462ae429082cd16560b8496f8c0685c307240f6878d05c2318c359907e85c307243c68ab900460b3459581ed199621dc3e4911514360d0c4b542cd83924e24011814918c615e455c8521039207b46038e3525760cd44ec8bda839331841708c070efa0b3459581ed00462ae428d8c810246371c1a9861b18aa04f45d2926d24462f6ca9a82b706660724026912709b244d2170c2e1059a2cac63080231572048c17a8ba5024238ec5ed42cd98c207b40118ab919020b34631869d05c2146c17a8ba5024235345ed42e183da2ae46408964859b05244b241ed85c2318c55c82ef004607b418686b3059907b655c81ed004614841708c6304620bbc630853b0ef60c2c603860524863b1c6e385670ad2209c595807918aa1d1462d8be91a164cf45d284ab0af90b8655c82ef004614842bc830b19110b363a285670c0908469d5820d0e8901d603a8179046507e63358ee682f301d4a888f2b0d160a14075855b02f20f1c0fc828104fa019c1878841057a0ac416682111c320cac3ae82e1130a0b5c2b992d685c3420423d8387073d0846108847b14ce003a166ceb3220d) (q (ReplayFast.packedGroup 6 0x21945bd8c10811f000c029804101020a0439e814917620a1470f91b300dd0206020800302920a0400c80530e7a020424580b5015e24543ff88cf222e1d743b288ff2a16501c4878b61075e01a45e78a26810307d40998131080602bc095405381ee04cc19140038502020406880531bd6023ca37800302720c84078400381020344047946f132a37ac00182810032010488b873d161600440a980730606521c094408f8102000c02980d10032217436793531bba023c09a923f0c79023e04080d110ba0a0407883211b36478414d812d047e04dc795405381a202041408041050a46ac04780530c4e51bc42f829b24da1b4c112822b05862292029c0410502020406891ab011e00441f5805281a30204140804101a237ac08f413581ba2722068c081050201041428deb00062604039863d294a34249604081826a0204068804105020a1415c8c6c80e701cc03a408181020374068801105020064020827d026a001c1f5808f03fa04e439e8153060605740a88073056605f4094809304562cc20aec21502a3517403a4139803204e410a83872a120e3a09cc90b240e057448441358db2034404084630022001c1f5866b01d6125430e408181a20204078c0110082001c1f580f1026a089c1158075027202dc0588914827306a41ac83cd167a0fea09ac6cb0db2004400383eb00324c1442b8233055a06a439e82b325c103c613e82810032445c047890b01e2217c9828e470a1a08cc3cb95cb00e608548fa80b1124233d448440f184fa00641158075016e02c43ff91ff12921e5a040c0d1050201045d180f1000e0f1c13e822b08d601d41c7958907f2154400880eb045601d4040858d027103c6020828106260be40688581050201045d18285130208cc36c83c70022001c15680eb031a4aec3358447004503461408041160e03c40688135025b367442f40d185022c1c02080d1025a13cc3b2863d062e09f414d945f065104b61408a5b163e14ac17a82f701e20e6414284bf160e530c00c875d0ebe1c7c39187250c7a30842d3887910ca3a9c09685d3042a01d4a439247016e1ffc18b412d8c1a0edc42f8b9a81a301040788281160e0064068875d0ea61c8c9408a450df903461408b07008203c4096863d01ba36e406886b5042a01d4165823301ea297a068c281160e054402080f1025a18f46dc80192b8e09f49e88da306520cb414d8f2b283e05fc2098e650b2e0344822417f8ba608cc1dd844e82a31724151827d1aa904b600c875f08da195c32f8dcf1aaa0a8ca4a40f185022c1c00c80f12a1609543b2875f247a13cc6e7925481e303c4140828507ea04b2078c281160e0a140a880f105ad0546a6b950b04aa34243af8f6281e30a0458380f1053604d617c8343026a0bc2078c281160e54fc2ca80f1016204de13e80f31a7a23ec16081cb02ea2ce2078cf2b08be571c193404180820a0407882070bde013c0bf8509023a03dc91783ef026e5444795822b030e534c0a88b1b160e296c70c925503660cac3ae875f0e46183c6af41b384560a1414082b3056a186c1aa812309ba13ac436415181ee081c6f58003066a529436891970642357c19582a1036e113a09bc04101e205fc91783ef009e047407b828101d602c422b845329ae06cc15a82bf0c36082c6f593530d5e04dc19a850712460c8400891cf225605448944321850a299a105c04102fe03c4917804f023a03dc1f784530366115c1e382810222244c583822b27a22d4431441b382fe0104078922f07de04742298457009e03dc14081cf1c9e06cc5a8930d160e001c8958e3d225106ce8988ebb096105fe02080f1245e00140788207041606cc56c83f902fe0a2e1d98f4e82ff00140bf81b3841603c402081b3009e0ad4002820705020a140d48deb250255f407b845307f2044431a832912a62c1c1d891cf1cb9082e0d980f105025444795868b0456061c1058deb2502185a105cf2b2a221a2c002817f850a05fc56c41b3800a01040788285245e1c0456c81b32a223cac345817f87e605fa0d9c041000a03c4917870115b2013c2f78207050a0fe41d983ab01e61e7448f81b308ae073c71392d1064106ce140828505ae473c653417f8516389a078c04101e206a40bf8075071209f4058858d0366262ca4c88f50ed60b2a0d9c23307f22454a0f417f808203c413e807501e638c41428ed91df6393c54a817d131503c6078853b036603c613e804104661a8c07a80f301e200141fc8ad9283e262c0a68101920a1a32078c6a301e603d400c827d011a0fbc05c80b1066a35b4948898b0d1a241469682c080830104078817f01e603d413e92871316473c0be940f0202066a0bfc0f3050203d413e8285131605f4a0781012a560d6419e80b9276d040613e82332b12241473440f1a50e54c4020828501d60a04078819b01e60fd413e822b0202450485491271dba175c5b382510066436430d809102fa517c10589f908b20b5a080c5e1250e03c40cd804101e654c419980f504fa09440bf8ee71d6a558408094a082ff011c07590171b4e427c028809111ea503c21c817f0e0903c60fc822b0cd60e4c8a0404185021a8c115804101e10e4e80b90ae86b7037472a43538c2218b454b434f9042417a1a3c28518d10cee8e884cc866b1e5c29c433380224f1c8538007239e125a190cb511d75) (ReplayFast.packedGroup 6 0xc51941b7800626da0dac003142d06ce0018a008353000c50f4191800628620c6c003145d061e00189c482ff000c520417d800627aa0bcc003147d05d60018a3a82e7000c503415d800627da0adc0031419054600189e68273000c51541378006289209ac00313d904ce0018a42825f000c4ef412d800626ba095c003134104a600189b4823f000c4f940ff8006294a07bc00313c903d600189bc81e7000c4e540f18006267a075c0031375037600189cc81b3000c4df40d18006293a066c00313dd03160018a50817f000c4ee40b9800628a205bc003134902d60018a088163000c507408f8006273a040c003140501e60018a1080eb000c516407380062922033c0031361014e0018a4a8037282c001c003003610b403a400380e6000c00d842d0161000e00c800300e6019c00d842d00f20fc41e6808f051614d200dc00300a6006c3618053000601e404080b9011e019c03c95d1091502060298075803601e40fa80b12b91006e03c81f50a76006cae49337011d006e63e853b0036000c03c94c7025e01d4927806680a7020402980788103000c18780808163000c03383f10df2023a040c281073601bc39e83c700f207d400182ef050a03ac0588c9d1c3e02046e39243068e209c27587c3100e22cc2b38569036a31fc5d68173029a24840d640b180f207d4001926900ce0fc4a8483cc8103000c17782851c3e490c41388b3193a0e6c03386970c3e0c0423f8ba880f301e4001806700e60284177828507e2020404786f90a6a02d46db83ab130a38a464e8fb903c225bc2bd882c80f302fc062807301e603d40018067045e02dc11886f904fa006405885351b6e38bc3b78921188e05d41208078816f000c03386f9003201cc11880b1016e115c2f5934317060ac406c853525221dbca7e9353021e141a062c003061e000c033808f0bd601cc22b822f01e603d400c80b1016e031406692910ede17441a0810f26a6469a066c0730006023c05b8457045e03141e38067056209f407980f504622b6406694fd19c60344001823104ae0a14aee908b1f96424c262802281a303ac008927b20d1033600180670462229c0f240c58b06000a05fcd3d00e5023e1fd808e816b14241ed83fb003502be5a885950499023e77f801a810325e41fa801a80f33a7472c90172061006e001828503da000c14082ef050a006c77e952b03d61e04a9b882b10f611fc1ac828500f22a5403a8b250102253c9628a5481030d641428079152a0a04a958efd12c6310c6738c3e80f30a1477e8ccb14a901d600180b90b1e555457095d100cd01ce03980028037000c00d8073846205e200dc01900060a04177864100e602e405a80af00f251d428481ff00362c82039c77f00060a04142807329ca2c5411880810ade01d460240818102000c1408a9f162a530c05082ef0b4e056c0918c0081030a0433040738c82000c14082ef043a000c11880b1016e028406e82ef00e60d6c2088cff0ebe01d42758081106e057c2b280f50945020652e8521164d01d614082850ace4c3c31380cc80e7000c1779243105621ec2aa800305de490c41587cb01420cf43eb8ab729724b1c626401b9e9e1b241dc86ee8007023c001801b008312140cd401b800610b41408285003601cc023807501023e7c0628093290e1d7c6c88041011e2f4c8af808d086645d2047c487000501060018075011e0eac020828501a10206047807507560ebca9880dd0d9a006c03980470082000c14281f5015e4d8c487827d1ace4e7c05f808101a3190465c40bf80060a043b4408180ea023c1d58041063901d60398041003654c4001842d05020a1464e9117017e08ac0408075063902060578080817f0a14001842d0502010488b801b00e6011c06282d7012610cc895408f8036000c21683cc80e7000c216801b079a000c020842d011e0eac29a8ad9000a01cc00d945d119a0f1c11983fb0092213c17182c6811f000c216807300820a041428e1f1c52261464e8191197d01ce00d8003085a01cc1e640818ede3d3a03ac003085a0a142958e2880e707d413e801b015e02d4a98823301e61834034890f1acd010600d8003085a0f3402081f5016a02bc13e8073046603cca0f85e922dd01ce02081f5003602bc05a8003085a0f34a988285023a0fec297807324e60d2c115890d00ea0ebc48786a7035629e43b5892480eb109c92c85c10fb101ce001842d023a0fec297801b00820f34140828522be43340a480731c3e4b9c24380fe80e754c41724041803654c4001842d05020a1446694630082011c0168093023a457c17282d68083000c216801b079a09f4119941f0d961834a31953105020a148d5945d05961ad44a986ad1a620fec1e095930c56525200dc27d0006006c020895f235d006ea98801b002a009420181f5000610b40398075109e0bea03ad53100360054012840303ea01cc001842d1f321074568401b80360a64039c003085a0a0414282d7264e047403a401b84fa3caca889531000610b406e938126ee1b34039925f00362b4417d92f70bd62da42b081d9023a02fa00dd53101ba1b34001842d0b2629e400d86571ffd006e00d859a80e709f406e9377245a010614080728007000c02983cb0006023c9c0805300820204140854d03521cf40a48bb1050a14848d98ccb29ca2e5443c8309079a))))) (q (q (q (ReplayFast.packedGroup 6 0x39d412d8010886700f408e8edc854f00f476e843316ee0dc4770403d86f600f411582179d3e07f612b8010807b3ad47738edd046600f412594a100f900f675a8ee71cea00f476e4145852a0b62040c081028a02042478bfc828b45640708464813b07f432f80e7043e23ac23a952105f20e7404e8145005a0a9c10b9150854f07fc153846a816b1acc3c28e2c803702d400d450b8a1614845324029850600a204cc1cb013117360f792828b9754fc3e845738b7215ca1bbc1c306ed105e3c4924a863b0c7420b429f853e11aa2bec6d50af915ce2e485728b6738c476c87448a971bec7e7439b891a0e6a27ccaef06722a62270c1f72b4e160a24ccb0f014a08fa20cc49304150576249815c816b126405a43f1a1924dd47da43d385720bdc21c43a78a96006a1cdc48f01e50de6249856f032106ce44181b28633197418c42a5801e4182148c6850e4607fa085c2910c3504061a680cb0fa503ee1fa810b0e820534911828301c207ec07d814d04fe00e45e68543020103ee14181fb00d2173c13f832301f6262a085c0e105b20fec1fa8e2f0a12548c16c828326ca09fc15281cd00c6018404b856502150a9601c827f05b24d944c58a210baa042c21f835527c6051c253410ba19a11744c8859109f2293477241098b9a0a12083c4eb27dd038608383fb0ca60084a65810706f20fe41d680e104fe00e41198ad916524d94729810902160a541c383d3004a0a9415493db08324662085c42d09c2521c169410987120124270829481c3041c1bc94cb15b2041c1fd823101c2194c493948705a60dc426c84571a921fba083c109020e394ca65865307de568c1a895128213532cada4107a996041cada80e107de49dcad18371074d041e9b2865311c2532c0838b510a6a3ef45f341078072394ca6586530a6a544c1d594dd2b4609541b8824c81c349aca65810b268e2b6407087530ca600841cd804d07a6041c084832b04fe00e40ea439b82160fea070d26b0eaa532c32980e10736544c45f804d29b90e6e070926b0f0e166c5f3839b29964d1c56c918104b63eca070c39b2996194c1f88015004a0384222950d0756027456c85351ed10fc632980210a350e6e3299487008a0302085c39b24d61d54a6586532b6a0fbc222810b2a250e6e93594cb0ca60084025804d008a00543c387550ca6146c944859b17ce2b441cd8f3529d90f661f886b307b214d22a8d1370aa10fc61f885c707f6111a1ecc5c707b104ee2df85b302750f6622383d907ad13f6abf84fd0c5d045e26383131a62129c2dd85ca8033006408b431980321bfa001c00306310b8600182e0847b000c11e421180060842056c003015901c600180708c1b000c9474605800619e22f4c003154d179e00186308bc7000c71f436b80320daa2f0c0030e21177e0018762898f000c26345db800622421e1c0030785174e00c91848b9b000c80945b18006184a0dcc019037116be0018a5682d7000c0b542d380060b4a031c00300c514f6001853c8a7f000c29f45ab80062a4a143c003050d12460018490821f0064087459f800625da2ccc0030f45163600c8b968b07000c386434580060d122bec0190e0515d600186f28ae70064440456d80062fea2b1c00312010dc600183708877000c21d440b8006102a1d2c0030749044e00181128ac300642cf4525800614922afc00312fd018600180608ab300644e0420d800608322aac00313e9154600c8742897b000c25e454f800638222a4c0191e4d151e00187f28a87000caa345398032263228ec0191391146e00c934c8a2b00646ff45138006238a13bc00304ed141e001865489f3000c9cb424b8006092a26ec00322491366001949085e7006417944d7800641f2267c003212d116e00c845a898b000c5b844c380061a6225fc0032b6d12e600c8cb48967000cab644b180064512255c0031aad129e0018c168947000c5a144a1800625d224bc0031409125600c8b40891700647cd44858032451a235c019296511a600c944888cf000ca9444658006509a231c0030a29113e00195be889700646884447800631ea222c0192ab1110e00c9562887f000c764443d803224c221cc003288910ae0019190884f000c6e0441f800643f220ec0191945106600c944e881f000c6794409800625f2202c01929010b6e00182da80bb000c02e40ab800602aa201c003159d10060018a3887ff000c61843f380063e721efc00327e50f6e0018c6a87af000c51a43d18006270a0b4c00302d10f2e00c91a68777000c60643b98032336a1d7c01925a10e8e00c8fe2873f000ca784393800650aa1c7c003229d0d6e00c8aac86ab000c691434b800634ca1a3c0031ba90cd600184088667000c57543298032254a193c0031b310c8e001876686430064a1b431d80321c7218bc019121d0c4e00194548613006436242fb80321e7a17cc00326450bc600189f085cb00643ff42e3803220fa16bc00309710b1e0018a148587000c9c742b980064f32156c00325150a6600c88d08517000c90240c18006030205ec0030179030e00180c28513000c14441fb800607ea142c00313590a0600189b284fb000c4e9402d803200b211fc00313f5087600189fc8417000c4ff42078006268a0ffc0190ba507d600189b883db000c4e841eb800627820f2c00313d107860018a3083b3) (q (ReplayFast.packedGroup 6 0xeec1ff83870b8e181413f85e70d3a022c072835f10b103962e3808101c218141dd83ff0bce1a741c4936504fe0dc422b84c7185256944e388a72136095c8c4408b8b8e020407083bb07fe0e249b2827f01160dc422b940f098e30a4ad2408b8b8e0204070860507fe179c34e827f210211ac42c40718ab6022c03880811ca609fc0248e9d28060c9ca5e8457281e024407082e5002210a429f82a1007a00b411782e71a92052c29a8ad903d1022e74e80710ada156a038c64b011602041fa80e1078e171c13f80410cc611040728e9d0a86062446480110e66156c0388eb0831329f42df8355078503962209018811706ec00840818116020432980410cc6066c1f583e726ca14dc87d408b8102194ca4380e50116114c22b804909b2543421e8145838a566a045c663033601041f583dd01150396331819b0ca6521c02083eb07ba0b4c045c1bb01050206020866303360fac2e385df00210196723853e80830204166804101ca09fc070808b0ca2193c0c486e925ce019427a935b070e0fea032c18901ca020407082cd25ce1e84032804104fe507c37482dd0116193c01c82a71d5e0a0c9b28e53078e198c4a183ef20f6051482588d5105e11720a2c03720ba189412983831e961ca40a24189811601040728039054e020482e828301c20fd41c38f490c9614fc3cb8db10952350a045c081059a0a9c02080e50072417414180e1297a14fc113822501160fd43cb8389070e36c49118d43029a0454349841d005a0c740fd88ba81170a9c040804101ca00e482e828301c252f429f88e1059a4d94729827f0dd20b74032808b07de05146fe845c828b10fc27980068117010407294bd00ca0a9c040803920ba0a0c070853f11c23abc166936504fe0fec84a894308ae0d440ac916529ee3d2c9568e570559019607280e101020b34973804104fe1ba4153803920ba0a0c29f822700ca0fec84a894307120e1c8b2935b0afa10841d74065854e010407280392132020482e828301c214fc166827f0dd20b7410c8eaf085a198c1f78caf2a4641ec23088d5012607e484780372096144c26086251f9e25441ff80650a7a022c14640e5854e198c0cd80e50ca652f401c8eaf07d214ec84a40e581020b349e2866303360a9c01c87e881030204020814501ca08c413f82a71d5e0b9c118804903120d1c0b8931f0fed06261188fcf2132001c0c4873500664d942298049098e1fdc6eb82b12b8a427454d8d4b211d0b662688ada828b00e442040e58102010401c84571081020607280810b9e0a9c757803704fe171c33180070fee271c3108d3907061ccc276909c81171cd404540e58102173c153907a8103010422e827f28be0512038c8a7138d010607285cf0082012419387f68083039400385cf0082095c83d404181ca173cabd80c30082049409d807104fe0a0c07083c7000e173c33187f72406271c67d862101020e0419f8cf881cb0104118884080e30104118866303360394038873d05b2148c03742d9a12a0a9e12b800680e30394331819b00e23bfa072c663074a066a020c2a701ca198c02042a7854e039470e82a701ca0dc467d42a781ca4bbc18f82d901c203941fd82a72a4609fc97380611c5e119c2558b4b0ad50c7e07280c325dd051601c8f6c81cb0a0c07283c7052a0d643299287297a1cf404082f7091e04e2072c31f01ca03840a2829507f60fd401c828301aa17a45f8431f81ca03840a282950b8e0fec14183cd1cd203542f480fa854f198c1e6819b054e33ec1b883ce854f198c1e6819b011a25e2138c66304e20a9ca3890831d4a134c7a042a7a06e09647ab4271a8f2223444b87950fca502c91c92331d35041e1778509096208c4a6e908128be386c22e85d50102183402e85770d7e041c68e424787ae02cc16387fd07f1057e02682c702be0ac412382890872055c1fd83f9046617aca0f92e705ba181c4a18d71053a13f41a04157a08e06140ab898a848f057c158827b048e10e402681690bb608341a28a26848f125c026861b06060f4c359834482bf0b1c1fd83d7058e0e242f5804d05820bbc34b830f06160c0421c85250572125c2588927208e158c68e8d03046a0244145874d0d7e208c40a815f0382091c3e680ce848f08d41eb82470942265c1989325207e2f0a0afccfd035612840af8331063d013616382bd009a0fe415382b7057e08cc3749151208d013615e82bf04660f5c0268d3d033e06644cd8432809b0af415f822105120b1c15b827107ea01341eb90811bf2117c9fa95730e1e4e24ad4833b08d7229c121422184660f5c1109151210210ce69e80b30a3509c611995db04e21ba406a915104f626044c542a782d2148421c42178022001c8989189060647648bd41f9812e018a08cd00f0c3500f60088217007a094475e403d886600f43a281191dca004439a861308d602441c98d490b9e05841ef403d807a3b7408c8ee10c4610cc77280110e6a0a9c77385d70cd6191c44d879903f2012412b8e9f0c223af41c982b5085229cc1348edf1d6a2e0c3a585a48c23094400841f988be4bdc3604119802200f476e81190c3618442198ee5007a3b74153829525ee3ba43a281f91f4504660088433023200f476e82a70c2a184622986108c2b0dc43604613849611aa308c25b1ce910ce235803d1dba115c219821688d7) (ReplayFast.packedGroup 6 0x3c61640af801e32ea04fc00f190d022e0078c9e8103003c5e34077801e2fe2039c00f171501c60078cc280bb003c039405b8616003c1c684bf2146130a02bc2990c6a07fa021c3ab0766160a015ccd1005501065f3931b0aed00e62eb87e6805f156c1f68926804f095c79f400f850600e4045808100ae0fe41fd80e10b8e09fc258805b001e009cae5802f26ca394c4938ad90f1614a404c832a805f038413f83f92b96517c11a822f05de0e641fd803926ca394c4e39403078603542e481dd297a13b422b8ad923aa1dc4197836112a2209c41188650fea4d3c1808c8b265a2eca013c00f00b600e4040805707f20fec070827f005e0124013840303f6109c1a383230602053a017c00f0072015c2c2864b15b1009e007805b0072020402b83f907f601c42e3936504fe0dc40248125004e115c956899903aa061416c95a4804f4d94204885b062e0cb423181d4801f016c11780390102015c1fd80711ca60104331802f0a06072c0e18027001e010c2f98049024a06ac2b19031030a175c1314043818617ca007c0390102038401380571ca600bc28181d30386072c1fd80710b8e4d9413f945f0aca035400788f90b2e53b402e81550722010a031c0151b8901767d5873c801f015c729802f0a06070c007402780ae394c0178503038600e404083f907660fec2e3936504fe0e241e5802728be024422f84690b2a003e02d822f0072015c04083fb00e203841e385c726ca198c6d58113001e00d412c8208804f015c0178e53007202041fd838907960e1c281805b045e43d403883c70b8e010402e8559001e09640318457004e2d44ad24063806a198c61c405d83a6070c0e580b3013e0e5c0d6402fa6ca00e4040805707f6016c11790f500c600bc13f83f909fe01dc1c3841d07660e2418b805d015e0e241c38371016617448cc40af8072020402b83fb00c60fe427f802f00ee0e1c02d822f21ea0ecc1c4831704fe4d9420e85f300bb55cc19580252752090a017c0630072020402b83f909fe0ecc1fd85c7005e17242dd84a91a6220f42c88577002a5674126402f80720204070827f05b6016c17784b10116015c1fd8071078e171c020866301ca005401780490716192c35c8f4900ba175c3388d03015e209c41182350482201c3fa80d323a21f9c843929c81cb00e49b2827f008220f442785b91cc6017407280af28be567401284b50916158c36d885881cb213c1b8840f0956045a057ca710db61612031c0390102015c1fc84ff01c2171c13f81fb00c6030c2cd8be7049a150c373868d03a21724725406383f600e4040805707f213fc1d9805b045e43d41fd80e10b8e09fc1c38389015e018c2e8810e815f07ec012823d1176039425480ae81cb0c7425a405b8072020402b83f907f603842e38e5304fe4c5c11989430dd24b9c27f94f700b603941c480771b1a0b2a072c0051ca64c5c01c8041052a017436d8a47069e035604882d280ef1a4c06a405b807201047298057262e02041fd85c707f209fc0708233128653dc2eb92e7283e022c03883c70cc64ad403b805a81ab2a6c4cb832080ef13a4547405b801e38cc01a818a80af015c0838039010203841e385c726ca394c13f80410cc601c4166821900b655ec1fa8e692b121ba4aed8e2f01f6022c258829b053a0354a2387e30fba1ec43cc861d0c321b8417b85f500ee2a3c076919b1056208c43d87f504ce25444768a7e81ab0354a9180e51a7a13cc152830312d2419a072c061081e039404980b320e617a2072d16f0a2602ec95284a680b7015c13f80390102041c02d85c707de0624072904304a2003a0c4c0e1059a018401c811106aa0b2a072c24f04ae43a202dc057020e00e404080e1078e09fc020866307320b34030807107ea016c2ee818880b70dc402085f9007203944468795115a016c1aa874681cb010433185d70c31016e020866320ae3f1c2eb805a80af00e4038803901020f1c020866300ae177407281898d2a51e2072c18900ae039412b8f8e8313096402bc0390102039408383c704fe015c92b827f007202041e3810701ca015c07780310082198c2eb8d2e80af01043318ccd1e763d041b694790bf2015c02d888d1e3a1e5445683a91e86139ca2f8f37040619cc9548f450cea1a047a682b71e71039601c808107de0392083c107007201c41178081078e010433185d70312169444a889710721f94a238a9d0549062602085d7078e198c8198035288e1f8c3ee88390f32358c30c90b307de345a083c64b020e08bc01c808101c20f1c2e3936504fe198c0458113031214d419f833d094605c44cc832b055e0a840f483f501ca537409d8e2f0a8620a49f184a683d3139c11783c700720fbc0f48091009204340168d49029507a602091c704e1062601c85c7010203849b2827f0562229c6aa811387ee120419a41078bae0102072c08107f60394325853481cb09fc23d80e505de02041fd852f0a12022c07085c726ca09fc0898301020d044e5f384ea81cb02041fd852f01c2171c13f9589059a03ec936847b0bd2044c993408b8102038413f83bb011611ec040808b07ea0fec07083f3077601c41e385c704fe010433183ff0c96348429a94dd076610cc09d80e51052229c4e38e592ac240c2072c08104fe171c117941f01f649b40a9940f0309022e325808101c2))) (q (ReplayFast.packedGroup 6 0x17c40e1822b008e0be48d08dad2755005e00b801f86e20a2497f8c8d07f5005e144865f079e0eb469f878506e256b2009c6af0512000c22c83f505aa004c7fe8377127213d400b801f084e04541e2867d1a9210e2009c00308b20a2448c80cf0026007c0348a36819f4d4c001845912320eec1e3842d0d6610cc29f8169028e0aec867408d8806514c2af4057829614d2001c0570006023422982c708ea0a2202bc057011a114c0018457058e033c3f7818f1a91033e3ab8f5a80af0234229800308ae0b1c23a85b300924d0c213840309b215b469e8347151210f47e095650eca1d5c3af84f509f610742d083f306c60cb410b8b0900670d541a1838c8007000c1f7808d08ae015c0a2803302d2033c0e793531c161e24ad4804d06a610a40c24145828a00ce1f780030065051613d810d86160a2202bc45308ae01246708a8908e6051426c4003821a000c046838704560fbc1e38056821b000c046822b04620fbc1e38457073e0434ad48149051200f485691571d76097c264405788a610b422b8091016633848778057063e0d0c1974003811a0e1c11583ef000602440598ce10232015e2298457039e4d4c89b86af0c1e015a08cc3b902d1000e0248231073e092c046822b041e0fbc22984570a1202846a495a72a5a01ac59c8003038e0c5cacd959703be0a241c083b3037e1d1435981bd226e340c34b8279104a347411a87f10d7e09741988382821b0124118839f04960234115845308ae3524ad3952d00d60c5cacb834519260d02067c08d070e0dc402480cf023202340b48457021a02440598d3d077210a4599410d846609ec26c81f7011a115c086899b03320b841d995a4821b13640468457009210cc27040cfab0233849e584051e020aa4ad0403382320c3c14493cb02320fd41e6838700660434024822f019e1d5c2af8dd1051204641fa810d27960f341c3803307ae033e11780cf079a0fd41c384b905124f2c110c381068205a48d9832e819f0a2432e860322ba1e5a019c10d045e1be401994db0aa2493a019c2b10df20b9c086837100920a2428480330166088411a826b0d2e08bc17795a700d60e8c18b802d0a724de40ef83810572033c180877d2a0634741b086bf10460e0c40a8331264a19ac0874221845e3524ad383cb00d61a1c2e9403386e20124117828909b215b42af807b0512097c89b818520623a742ac80550066001c6de89331a2e0a4a08cc2892796142408c823307ea454413b8da9131606fe29f81bf0445046614493cb02320884144411982320a249e5850904470ecc1a292bb0701046614493cb07ea01241b8808d021a3bec1d4823322a21e5c1c385fd11d6088c1d280570d2200b411e84f706b20d3c08c816888bb163c214816888a303cc31f808e83530fb405281a884eb09d45b18cd6889f0e2c15c41a994da18fc101403f807e06a21e9c3d30701111e1808e468837097c14441a983520f66249819a871b123c1c643b9863e161c197438d891a031202dc6b30a761acc63e805b1b520e341ec83b9054d0f6612b916287730d44216953c871b41dc84a95dd07ba066a02dc6b32905006639c873b0d66016c22a86b7071a00641ec84130a920ee42988c57124d0f661c682c680330e3416382bf056a1abc35b805b0e721cec20985490b1a0ee4355944b042600621c6c73b0e72016c228838d0d560fd21c6c58d0c561acc1fa8fb707f5091e3358eae80b71cec02d924b0186016c123811d06a20c842a4841b12c2163430483f4848f1cec39c86b70d5e4204a0286ab2571016e2c983d900b60af40a482bf0d45016e1ec8593041a0e3439d9519048e016c16042478d5e1adc11884cd0735003e007824682bf003c0af404d801e0132110c00f044110fe00784988877003c27c41b3801e06ca1e9c00f07a50276007809c85c3003c17040ad801e02b2001c00f000510e600785e2885f003c2f04429801e176a210c00f2b251076007842e881f003c2d8440b801e16ba011c00f00450ffe007899c87ef003c2d543f3801e12421f6c00f0b3d0d16007834487d3003c2ba43e7801e10ea1efc00f08150f6e0078afc87af003c2ae43d1801e14921e7c00f11bd0f2e00784bc8777003c2a74277801e09da1d9c00f0a0d0ebe00784dc8753003c26b43a5801e133a1cdc00f09890e4600784be8717003c2594383801e12821c0c00f092d0d7e007846486b3003c2274355801e0e6a1a8c00f088d0d060078438866b003ca7d432f801e0f7a191c00f07b50c8600783d6863f003c1e8431d801e2f4a0b4c00f02d10be600782f885b7003c71342d9801e397216bc00f17890b4e0078bc0859b003c16b42c7801e0b1a15cc00f05710a2600782888503003c140423f801e08fa156c00f161d0a760078a988537003c5fb4299801e29ea14ac00f19310a360078c1a8507003c5da427f801e2b4a138c00f15d9099e0078b8482b7003c0ad40f3801e03ca131c00f163909360078c2a844f003c5714219801e2a2a101c00f14d107e60078b8881a3003c06840cd801e0332062c00f018902fe00780be8173003c05c41e9801e2eb20eec00f171d06ae0078b648317003c57b4189801e2c0a0a7c00f15d1045e0078b5e8227003c65e410f801e2f0a083c00f155103ee0078b4c81db003c5aa40e5801e2d4a070c00f17c903560078aee81a7) (q (ReplayFast.packedGroup 6 0xb2c007819f045a06940ed802b131610c4ad2854d1a8a0102015c0bb016600b2010c2cb06ca0d8c0154001845604a40448453008a288400080211fc23f0a010c1290112114c000810b2af604a42298a2115fe2884094845308aa41e4216866b004233a412780c71d823504a1e8853060a161c036402188a604ac7514001821604a404484532af611542168a210002008426d910107ba55ac41d87e519d23ab4335812b82a6021a010c001025202242298045027611542168a21032e2ccc2a5866b0af22322000c04514420004010854a800304a404484532af6042c010812908a610b4a0c8d39008a04ec1c2883b0f7e3abc0a980011849042e094808908a608bc022813b08aa10b4510803d0c36415482d928709b60dfc41987991f4a042c6b4903d21aa1894336939d06fa43742fa85f70ee61cac2d1875082172884117804502520224229813b250e186c22a905b20aa136c216837f2af64cd2022ca21021604a420a9081001e011405e8289045e0e94016819f04de076a085c2c7025601345108143051208bc1fd8e6904de0fd427d8a1d0216024c289410b84ee14fc08541439442003c840412b825228842299080825308ac1178a211d3a42044c58093018201140c2812582a6018208ac093008e0302085c22f179902d61a88411058d018605a873c801f34f4022824b013607dc0929493099a04c495187530eae09ec007843d00c208ca007d40f033201140e8810b01b61ff429a8477001d042e0d2824b0166024c02095a4820f061474e8155068103260838534816f124c07f409b8616024605b817103ee133419d827b0ea60cb4a2f89c7012216e42e4809b071e092c0238b170542115c016844300120fd4163409b824202dc0b884cd0ea60cb413d89c70b8207dc2a283c3016e09ec0b884cd0ea60cb44e393890136149a05bcd3d0616100c21380b70726011c9e885bd068e373415a832d26921d743a9875f0e3e35141b4822b0386357c30780c9021612dc1db83b1058d042e2818b510b2a2b641df91b5237e40948e091d91e2503265eb916a816f0c2c05b8ec3059604449e88595019102de18582cb016e1d4c1b481c104f608cc04d82cb0242493c28040f18926019a074c49301d9035624980e4816f0c2c13d840301aa0e4c05b82330eaa103473d40d58806026c2de832d056a070411983690eaa51ac27140c9830a56944c58d731d3902de2018393138e08cc2e0946b0451026e3c4871b24ea1cfc04d820d2755026e9af840304f60c2c95181c111f64a64a018393138e258411985c11c49021e04d80d5010e080c1a18067014a078c05b8023016a1cf43ba8341085e03a4078814f0822041c11382d9111e563c06481630432048414e410788220eaca8b847109524c4c17140f18046026c06a80870406019c21780e90eea0d0c0528571279e0ffc18d82da81d3019c04d80d5010e080c1a080a5016a1cf41448107262214440a74087816e026c06a80870512041c19f92bb068210bc16c82db0cbe1922043d38903ee026c06a806703e202dc01180b50e7a09c4462887910ea21943fa886901d210ec3e68121043237b41778369067609ec3aa87530eae0a8414c8999046a517c9a792ad04fe053c25a808707fe10bca89934681d3008c138869d00ce07c48c987090e16053c14e858b2a7e2c5c15b9188816f026c06a85790045026e01180b50e7a026c2bd856901d2080a04dc0b50e7a3b0c217809b029e0d0403381f1004609c416d88c510ee1f2405b8203014a1f5c7968107053a1e24090935f0e36382c35780190a921adc0eb95810a2a1b5a05bc149277213ac08340b58912019a043c6bd0a1e13ba033c1450216021c05b80b500ce045407881291d8606da094c72910d614442ca8872821704a404380b7022a03c47b28284810f045407880b500ce15bc140877f03ce05941f686650cd60a1408588c710ea21dc43487c925aa3b0c0948087040e4d7c0908697119604aa043c11501e202d4033856f06921c4c98e84cb010d042e21782810856147c18d8128816b0a0408583ed0e320a1408a80f10b1202d41ae81291eca02da096c3ab04a9026e2c48341272a026a08ac14b016e04540db833f0512050c1424115829602dc0a28dd102921acc14281290a3e0454275408785021de428f80870d7e1af41a0842f025604b417f83ab1a85052e9dc83ec828b042c1404143850215e495d8341085e4bfc21541158ad203a61a0933d01d1042e243873c81d3019c249814e819321e4432932d073211cc23880c90ebe050a067c639004502a600991dc8137104468989410b1225c40bb84df28d1025e15f823280d316d402a8c6e804b341c9e99306804319ac011401781ca029406840158c360f8408586df204d004e00981f70f12105c00b8dd1129a22c4211809b19d6008400a80250126025c8e5844507563c2c35340178026105cad481f7003249d489b801700d20dc405d8125039205b42424069857a2d5a00bd353226e105c3c481f7126a026c0d64013802e00640094017803e005c6e88320802701a41b8801f002e033c05485ed00260fea067c09306e20c4c46c80e88153083400f8017009a1adc3578d4907960b02034c01f0e8a2554840401f9086084494a4017851246841158391002e05245e640178512197c0108017003e0dc414480e70152) (ReplayFast.packedGroup 6 0x1960048015078e097c00080650126001c00880c7016a031405284c91ea902d600880070012097c00080b502b602947aa86430d61031e049826301da02d606780868127024c131833f01d9024e19e80d280cb0194249834a80cb001c118800100ca024c056c08d0605024e00880070426002400a83c7000207ec1ac80650db20c0c15f8dc504d603e42ec801d25d90236286836b01be0dd2032c011001200541e3825f00022cd40a9806903523d52017c02f04da196432f82310002085416a829f008b4dfc29f402f84da08c49168009808e0024061839f002a009400183f5005e38bc13d823c801302b423a827b002a009405a8093034606740048047008a000c118824b0292019404683c528a6162c2e184af018e05a41a2864c818f16dc2e180250462000415a81112826155a05ac0ad008a0094118804701690196000852f00c902d6001801500020fd422c8313064e102404680e31c1a0f047238b00813b00541e9809d06b102b608a8025000600541fa816b000202b4236846f08264684a908be104764a52056c16b002a004c1a0832f02d209ec8d98380808b01140568455022902b6012804508ea159c284827b09d60e02049c00307e901160128003046201143b287570cbe197432c80ad29ba08c49de824b028e01bc22c8093058a05aa056c3290df901160128003002a08c41258047000225642af80c108b2004c022811115f6008c31f849302fd011602380010abe092c022408d80020c4c193840928a628da017c0010119009600a83fb0462092c0128005007a186c0aa806100ce021c1b8845708ea3aec2688482804b08c412580470002007c012802f0e0235d418c8da90222157c022cd4904f100be1b8827b0089009600f83710bde08c413d8047000247c428682d501c656e44ac8161122a0f4a00fc3fb002b007c0288eff003e014400a8ed9020e031c9178840802b014400f8015046200940178840804b014400f9177002a08c4028801f04ae38ac1b88475058d0056028801f0e9601440068e3304b60fc412b876d04960054023827b003e0854012839507c5009612886d900021b7c39986dd21fe3c541c9815302920094547401f84f600fc0d9801f04b60d4400686d905d24cec415887b00020364056821105f20b1a056c0a1001a1b64174933b105621ec06c845f298603c40cd80b506f202b2078c19b001a124c46281b481b300342b3858f298623142cc401f86a20b1c0d9803f0002468423a9311003e0f640c887d701b1034e1a180d281070004883903280a33694006c0f1046203c4917800c8067096c743400d801a014407e94931d8600cc04140fd801a03f40858083024a07cc12d8cd8824b020c1f5825b07ba39e2085d22f01e1041e726825b23a503f60788051001a011c07e8b751dfd03f6299800d00064a1c144805123da0f9a078c00104660c3c02840978002025a063d22f005d026619e8aaa804b217c012406d849a18fc6174051801a01062468040809b026c4374041891e0342013c00104650036207800d0462251c01f401d8512097c2fd8bbe801b103c72d8001809a01b407e8269045e0a24115801d058254fc19d8e7b00021e2404c8b6c8003003400080410b2a117a00ec06d04d2507c07e822b001a210411786a305120d5c020842d0dca0a8c00e82b716da21640138051078e20048b54051801a08ac134822f0d46210436e806d283e156c020842d00a2031c79e95151f1d031e92b82590bf221c41524051801a08ac134822f0d462104036941f0ab6096c12b87331e821a841d788990936139c695402790b21b742eb855b005e249c0ac82fd1022203c41c87e1112621f4a2383d5054a096c7a0401d80da182c134822b001a08bc16580c70eaa0b44028801d048a16e40138ec304ea1b2449382d90c7e15fa013c269045e01b41398001283e1d9423c800d0456156c3518027124e11f40ac8ad50902019a013c269051208bc3aa836903be01b41398001283e1d9423c822b05961a5c00688410ab61a8c020842d0a1214eca4583c726a6159c013837b08ba05a415c86e109c9009eabd80271352054c0444027804e406461281531e39009e0138f8c818f01b41348289045e08ac16586e5018e0d9c3c68789249e1512063c60b04d20b4400e8d2880db09a41178289045601b416082dd05be04846a9868d1626049a036c269051201b445782b7060d01b6115800d0ab608bc351806d124e0564044c0f1010d01b61348225045e0a2411580410a7614d4911806d03ee1c3c12082b7093901b636a814d11761a343738f21120a16e40dc854680830034020832100da09a4a0f828902424f6a036c04d04aa0c82026c00d008308ac840400d845e01b404d8407008201b4007822b05821a24026957b01360d5c72c898b030a031c2168e9d0112054c43e883b102600340c0842709aa0aaa063c06d0456003c0c2898b024a3a72044ce9d1cb20f943fb406d851209a411583a50002262c74e847506420d040a9843303090136115800100060134036828904d2411c23a810680db08bc0268003008236a4115809b04f6503c0ea81572b4a06142688de6809b0104000800f051211d402640418456000411782cb001e0a2413b82690082000c4c58701001e0a24022c4750a7d0106117822b0596003c1448269075209dc1d280011a7a)))) (q (q (ReplayFast.packedGroup 6 0x15ec9628493011221dc105812325e501a6188827b083e487443b87f10f9221d43fa887910ca21fc2bc878d0c7e190c31d808700de01a434b869b0e661bf445786bb05a601ec22882ad01f6062c080823709e20504065826102ce0974051851880f74b1c09185c5087d01be31f870b0e5a0ab44b5823e80d34abc31f834306720ab202fc59500be575a02ccec300b101869e8805fa8be230a02cc53500a700c4029831f00b203cc000802d09120dca02cc03100a60c7c000848706e600b61d58ce10ae62d6c6f983f5070e0e240ff82f3095a00b2029c0530111015e249808680a7079c29780310002142413d830b1c8e016402f806100d2048c037877f258a21dc3e48057016e14bc1a18493090e2bcc09c82b90192014a037c0690af6005c02b833500e24b141a18b4e80af000402b40618a1214bc0f3827b00020c2c723805900be0184091857b118a21e443b87c30f9226ac03780cd014a1224240951d03d20a0c0b280c9021d01be24980011c8e121c0a8806f08fe0792037c0011c8e14bc06483ab026a09545798343296a047a030c09b0002391c011849302fa0bd4916812d02d101660f3852f09ce142419b816300c21dec3e293030046254402c806f092605f40ba813d01ae03240c6406180d2048c2bd806080d3008c249817880c3058c19b849f0f8e1f2440a88770b4e1d243bf934103f1017e030812300be0a6c249821c80c30574011405f8af6231443c87c313560e0a023d35f25461c6c02340578e364d7c9518233008f0704aa54045806208c400088d30a7d006e00d806680874dfc1de404180620854019823105120054000845f00d206bc159808d05f60e742e59295245a0e6c0228278806700c41448033010a0c82019c03100760182018d3890a76027411884cd0eae01049c481f7002600041e38043008e015c0d681a703a214d415f82b309ce112c27d84f7067601ec04a827b04861884018803304b600047a98f891ee23dfc7c582010bf648e433b85d706da516a019c3c700be113c019405f80be113c050405f8002029c054940b1132211c3d3805f02f502a6054829704b63e9a054c00104b63d5a053c66f1132096c7ba40318022001c01880a70cde226488540a7800e00442828297113242d2018d1031ef644a489682050062040c2f240a184b63eea02bc1f7039605c413d868c808f010c04e93890002084c0238057062d011e04e804304260854020938903ee06b40e88535092a0e5c7174043813a01049c481f7002607340e9951928220afc159804b0262239c21e844f01f1010613d800303ee004c02380b3017602741189389099a1d54172804300820fdc94382f507d1010e01f83f50a6a02ec05980db0085011e023809d8616009a023c231008e03042668ca10641004e009808ba7720a22009c015002611d419080130b1e1164001845e80f300048d2403b8036124c01d4069a7960fbc230403b8076006c14480150a6a4bfc240828c8077006c144803b0a690176177809d051100ee2848001004646cc01d82ef1c8e0b5a01dd2df002a13ac240856925fe0a5418f80a90115006e14480150a12006c0ad803b01a20bdc275853500d24bfc8d992df0ad20c7c06280a900b900ee01191b31d86031200dc289002a142400d803b00f246cc0508535014e4bfc20040a785120054000844705e213ac2b4847f25fe0c7c05481d881433b0c144803b00f246cc00d8001011e0c3c1198401010b11d410a8289002a00048d0865f0c664a545f083092b5608ea03cc03b00360a2400a80851d86061c009847500d201e2042c03b051214240bf833f2576121c0b4811b066501e61668085057100ee01d85351d8618fc03c403b803603d41448015000214bc0588173088e03dc4c18079002611d41c0401b8efe0a2400a8509007605cc962887510d215ec1c0835f08ea4bfc98883fd00360e9a01dc1810512005428492df067a00ec00584870fae11fc1878c2700d2078409b9311026501a697f81688077060419e8d250016209423f87f1031a0a2400091a1046a2bd48a8400b8076002c05280668077002c05280690a1200ec0ad8173024614b201dc0a505123b1c27580ab02d24c44143400b8512002c017806901420054284803b01e603d418f818709d6121c2b3840b08b60dca01dc069001608c4077803c8017002c05380a506e600ec18f8289002a000432f847525fe4f2c1d68413046614d41f78dd906b500ee00580a7014a0dcc0508289002a0c7c9e583ef2511002e144801500160fbc9e580690a120c7c0b4828927963b1c1c0400b8892028401d800b1bc602b4000825900fa3a6a056c2591d45002e0508289002a00ec1e3825f0002002ca3b8d7904b240d2005c28904be00541e380a1007601a4abd85090b52369c00587b7051200541e3800104b240ec33588c9242a056a034c00105de08cc144804f8022002400380b5006208c400a83c704be175c02780ad1b0e00740348e7d012e4b82056c04f0012001c00880b5006201943948015078e0004859844d16b9013e0038009002202d4129803100ca3b0c00a83c704be000405680692142013c3358016809f013c008800700021b8c36e90bb21822e0c15a90b51d2e10d485b40ad8012001c00880b500ca3b0c118800102a602b42aa40b5802a0f1c12f80011eaa175c049c66b1c05) (q (ReplayFast.packedGroup 6 0x4204010c7bb084a018c010404b801e0d4c0c2402f8ab60d4c74e4017808a1e2439f894d123a3b0c9af801900160294000818104620da413d81c305d600bc1f88493002d011600c800b014a060402282bf0462022486883930087010c2e64045808a012c00c4055a08e3a740aa81848097002c0c0815f0a92521c26c83fa808b1acc00c800b2102249c022804b04aa0f42025c6b32102002c493804515b20eac1e840458682526c12a404187f22b641d583d1068100ee13d80308033029400c803a805f003c21392e50591006600686d9005a00541a882c700324f6c020802f210210bc29d800f0616055a017c231058e0d44951836f038a00bc1f84041858e0054016835100324f6c00686d90082016c11882bf0a760a3c21781ef008709445134041858e00b41a880010302010422c846102d60c2c1194041802a00b400c93db0bd60104781922f2101010676c845e8033026c705935f003219a402d403b891e00fa018c041051200ec01887292712010c2c080450636254403085950686022400585212301011602b80308087062c24981f480770a2401d805f1d86124c0f540418512010402180668083012c022803b00be01549c48041066e2be202fc3110db201cc359800d00161c0202ac03b00aa00ec02bc6d900190156761831b00962e1c28b938912a201bc57c404b808a18fc01883110db2003418d800b0e02099c34b851711124e240c5404584fa124c0d540419d8600ee020849303f20a2401d80310082124c039403b808200ec021c493053100ee18592a303860104295804305ea000401d8493022d010e020848f061614ac002805307b10106097803103d6022c0fa824905120c2c03392a3038600044a8896f024621e43e189ab03da00ee0908d8105d6432c29a894d056a0752018c0310c7e02fa018c041051200ec24982990a560c2c0008031000a0bd408b885f219606ac0ea8339056a38ca01dc03b0926062a01dc289007601042498299035614ac0c9403b8616048404d803b0083124c0fc403b8002124c05283431eaa0a6408b8f7b059e202a010c02126be06c42a0403782b20e82019c00b1c0d00be3a288b108aa1fba016c0150511006e16588090581002e000800b04660c3c00d4013805a004c0058001054a09640178f55000642ca017c0130022001c2eb80530512097c1e38092805b004c00580530512097c000802d005e001c1329032805f00b4005805300260a2412f802f000e0994041402f805a0004029800b0466004c144825f078e001c132903107860c0c68290c120320ac421684371d2242da016c0110027002c029828904be00040098003005a06ec12b84411d363abc1238d64805b004c0018001001608cc17783c70a12095c016903b1ab640d433580371ac611044648b6f10661ccc397872d0bee17d43cc88851ab24e72016c2570016004c00180530512097c02a802d14ee00dc22082570026014c00580032af60004119828904be0f1c03e92711b0620c441a91eb113a086c2d686010bfe00bc2498646805f0bbc19f87330e5e1cb403f830f00d900b6abd907b24ba1ac2009c0530512097c12d800b0002399c2ad880d078e33341928e028017014c144825f001208c4009802d005e019401e8033001603bc1a5403380020f1c7c48f531f161764049402f9d86006e029801b0076015a016c0530512004c0178001005a1acc29a806922ba0ad42c688b500ed00b6009805300d22c1c15a953f05120194118800900bd004e0438013008214242b384ea8027014c11880410066000400983bf005a0e02009c0530512004c004804b00024724a8c82c900d601e41c0401380a60a24021852f042a084c0048033010e162c009804b00020ad435688e50ed633048e48727052208e4042404180a60a24004804100a60a24004804b00024724a8c804500d601e4046406b842a084c11881710cb6386411d8ab50542182c11c88d7076a2ce2022c04b00a60a2400495192392085410980330b16004c00082c9084201ac0e0804519be22d4a09823904761d7c2ce8561010b174c1da8602808b004c0298289000201e402280430ed61ab4393827880d7012c0298289001254648e48213006600040d38b79062a05bc03c806b008a0fbc02185530ed5012e02982890096021401980950342023c046409580a60a2400480410109023e073865f03b61212046c05300260882043c0530512002402040858096014c118809700d202141448231001201941598069160e54fc02f408580a63b0c4a681050a6a0eac1ef4077851201e4586847f063901a6005804f84620a24004804f1ef5017e2ca8b511f0e096c00540598112016417a81210312124c075405981aa0372029c0530a6a01647618053006201a403b827b00bd01de186805900a624ec03480290f1a026c00083691a8a245c0e0832d065633dc13d945f0466117c159811d11b501a602c8ec30f1a014c01880010df21bc41b481c10386071471080690b2a01dc2de832b0ebe09ec02c809b0002517c119845f023a2b443f7832280ef00048cf4069a7a254fc46183c928bd005e0728017053607e45db811280b3016402980310a1214d4014841f000209ec1888233041e01a403d857b010a01cc06280af010e01dc1a680cb014a04fc19b84ba810b01bc19b841880f703a4047406f8efe) (ReplayFast.packedGroup 5 0x124c247819a8027000c00f809b124d0036001801700121b6442892811d8655f43c69389001a00a434b808903ae1eac28580e909263534156809b1cf60ad4493400b80420ad486540098006014c02840038006004c016800900160052009c05d0013007401e80271bd6106c0098701000a4a0415f80370012060c5478cdf14b5004e0168deb002500760138215005a37ac20d801300120094380801d057e1ab4018811d0a3a00bc1a0403180260fea017c6a9144d0096032803080130024018401f84be075200ed4110061006e12f8b128033097ca07401580820012001c30b00360c2c0018231051208bc12f8015207242548d48eaa802b0a2400f80148007083c0138003061600cc1fd802c800707f4153801d05ce095c00e8019059236a4a2387db23d600d4001822f06160c0c144802d04be0f1c02190bb217a1344426401d841e156c00e820f1081007e1878040803b08bc12c8035041e19ac1f582570411006e005802c8033083c00f80450032006c144801d05de0c3c18082b1045e009400a83d709620dc4001847500820a24107904707921aec01740258092073c45889590181006e1858091001e13340fb82cb0eaa4f840ca8689039a26546f24019803e01141b880c3004a09ec23a801b05620c3c0e7801880370114061801f009202f4012827b07b60d1c1458427041e08cc10f8d3d0596006c2f5829106590116107801d055e08bc18591c70512129412f87db23d6083c420855b0b6a441a021c0110b6a001a017c38105720e2c68e401f804a007c012800b00290096086801c80434a8c4a694e8803b083c013401982d20c7c1c082b90682228c19740178002007411981810032005c00e8021078e02940128ccd0512097c0008e670ab6024c42040258302006400b801d0042002c49383110081008600583fb0042003c1ab80c3001615b422b8055030a411cad284d11549008621380c300160a241fd83890ada115c17681192b49007600c800b030208c400e824b0726010c044401d8032002c05282310112434404b870107e2005c00c800b014a00741a1849300e100767c8801102b23dea00bc017008a006400583c7014a06047618021004a007406181cf07f500961448181004a08c402783f121a20262010c181014a0064022801711623b0c144800b078e008400e8231009e0fc419e84930499008600089590585007600088590ab6399c4938ccd10821b6c00e4017808a4d7c3c48019001600040c0891d129a22c400b823306c600bc02580212102030c21381cf001e1d64904402186c61e24458894d26be0082025c00b0f121cfc38b935f151a22c44a681550096))) (q (ReplayFast.packedGroup 3 0x191405c8015003a03ca00ac0030002432c1a1801e8023022400880ff0c7e0342008c00300762144940957d0f1a075c00982bf056a289c0178e7b001b094400c85cc8017000c004803b001a005402080030112005c0008005092600449dc80e500260bd400581888023005c0448493000a0f1c0008013004200a4003801105ea12240128339013e007404040258052077400e80e0802301c419c829a800f001c00890bb004a00e2014c003009a0acc19d4025800a289c85d82b3059e443a010c003000a000403d80e500b20bd415681890672432c00fc2b3144d007600184cd0eaa143486582eb132a0acc01591c8802b) (q (ReplayFast.packedGroup 2 0x40448521004618fc0bf40018016019c0018009001600ec008800500020bd400b83c70026005422880290032001c0628339047d006600084870c7e01d400e811e802b001417a80190c7e005406640198006000408f81212196082c1598337144d005e004800b0022001417a8001007e009c24680cd018a) (ReplayFast.packedGroup 1 0x30616000c01d8009001600047618067000a148408440058006019c3c48013008e001400782bf1ed2006c39f4005944e003401740018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38936 : (runProg 6 (evenMask 217) (s38936,get4 s38936 0) p38936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h54 h68 h76 h84 h86 h88 h90 h94 h104 h106 h112 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R Z7119 u94 94),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4849,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1880,(R Z5710 u106 106),Z1880,Z1880⟩,⟨(R u49 Z2609 49),(R Z6494 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R Z7262 u116 116),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4979 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5809,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2932 49),(R Z6726 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4116 u76 76),(R Z7483 u116 116),(R u1 Z415 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5122,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨(R Z3121 u116 116),(R (R Z6845 u68 68) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z671,(R Z4649 u106 106),(R Z7723 u94 94),Z671⟩,⟨Z1735,(R Z5492 u106 106),Z1735,Z1735⟩,⟨(R u48 Z2364 48),Z6220,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3273 63),Z6974,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7160 u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z949 84),Z4868,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1917,(R Z5733 u106 106),Z1917,Z1917⟩,⟨Z2700,Z6549,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3823,(R Z7296 u94 94),Z247⟩,⟨(R u90 Z1267 90),(R Z5003 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2102,Z5837,Z2102,Z2102⟩,⟨(R Z2987 u26 26),(R (R Z6753 u68 68) u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z470,Z4362,(R Z7624 u116 116),Z470⟩,⟨Z1490,Z5147,Z1490,Z1490⟩,⟨(R u48 Z2255 48),Z6082,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3164 127),Z6886,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z710,(R Z4738 u76 76),(R Z7760 u116 116),Z710⟩,⟨Z1785,Z5608,Z1785,Z1785⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6276,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z7000,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7192,(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R Z4888 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u54 (R u40 Z1936 40) 54),Z5762,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u54 (R u22 Z2769 22) 54),Z6612,(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩⟩,⟨⟨(R Z296 u86 86),Z3875,(R Z7352 u94 94),(R Z296 u86 86)⟩,⟨(R (R u90 Z1335 90) u94 94),(R (R Z5022 u76 76) u106 106),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2141,Z5868,Z2141,Z2141⟩,⟨(R u63 Z3031 63),(R Z6783 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4502,(R Z7649 u116 116),(R u15 Z525 15)⟩,⟨Z1516,Z5169,Z1516,Z1516⟩,⟨Z2301,(R Z6128 u94 94),Z2301,Z2301⟩,⟨(R Z3226 u94 94),Z6908,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4759,Z7845,(R u79 Z742 79)⟩,⟨Z1814,Z5640,Z1814,Z1814⟩,⟨(R u113 Z2530 113),Z6328,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,(R Z7042 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R Z7238 u94 94),(R u65 Z126 65)⟩,⟨(R Z1150 u24 24),(R Z4913 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5786,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2855,(R Z6692 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z4018,Z7430,(R u79 Z341 79)⟩,⟨Z1383,(R (R Z5041 u76 76) u106 106),Z1383,Z1383⟩,⟨Z2157,(R (R Z5988 u68 68) u94 94),Z2157,Z2157⟩,⟨Z3089,(R Z6821 u68 68),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z620 15),(R Z4564 u106 106),(R Z7691 u94 94),(R u15 Z620 15)⟩,⟨(R Z1631 u24 24),Z5443,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2344,Z6174,Z2344,Z2344⟩,⟨(R u127 Z3255 127),Z6934,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4812,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1832,Z5672,Z1832,Z1832⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6446,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3493,Z7072,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3578,(R Z7124 u94 94),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4853,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1891,Z5715,Z1891,Z1891⟩,⟨(R u113 Z2634 113),(R Z6514 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3773,(R Z7269 u116 116),(R u1 Z212 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4983 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5816,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2947 113),(R Z6731 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4146,(R Z7578 u94 94),(R u65 Z440 65)⟩,⟨(R u84 Z1429 84),Z5128,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2242,Z6040,Z2242,Z2242⟩,⟨(R u63 Z3127 63),(R Z6855 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,(R Z4661 u106 106),(R Z7729 u94 94),Z690⟩,⟨Z1751,Z5506,Z1751,Z1751⟩,⟨Z2382,Z6230,Z2382,Z2382⟩,⟨(R u127 Z3294 127),(R Z6979 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,Z7166,(R u65 Z30 65)⟩,⟨Z969,Z4873,Z969,Z969⟩,⟨Z1922,Z5746,Z1922,Z1922⟩,⟨(R u49 Z2719 49),Z6566,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z264 22),Z3847,Z7333,(R u22 Z264 22)⟩,⟨Z1277,(R Z5009 u76 76),Z1277,Z1277⟩,⟨Z2121,(R Z5842 u106 106),Z2121,Z2121⟩,⟨(R Z2991 u26 26),(R Z6758 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),Z4426,(R Z7634 u94 94),(R Z482 u26 26)⟩,⟨(R Z1495 u94 94),Z5152,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2260 48),Z6098,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3177,Z6892,Z3177,Z3177⟩⟩,⟨⟨Z719,(R Z4742 u76 76),(R Z7767 u116 116),Z719⟩,⟨Z1789,Z5617,Z1789,Z1789⟩,⟨(R u49 Z2509 49),Z6290,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,Z7011,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,Z7198,(R u65 Z68 65)⟩,⟨Z1075,Z4895,Z1075,Z1075⟩,⟨(R u54 (R u40 Z1940 40) 54),Z5767,(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨Z2806,Z6626,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3883,Z7365,Z300⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5027 u76 76),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2145,(R Z5956 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4518,(R Z7657 u116 116),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5176 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2314,Z6140,Z2314,Z2314⟩,⟨(R u63 Z3232 63),Z6913,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4763,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1819 40),Z5652,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2534 113),(R Z6338 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,Z7047,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R Z7243 u94 94),(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),(R Z4918 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z1981 40),Z5790,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u54 Z2870 54),(R Z6708 u116 116),(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨Z349,Z4042,(R Z7435 u94 94),Z349⟩,⟨Z1390,(R Z5048 u76 76),Z1390,Z1390⟩,⟨Z2191,(R Z5996 u68 68),Z2191,Z2191⟩,⟨Z3094,(R Z6828 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z633 15),Z4584,(R Z7696 u94 94),(R u15 Z633 15)⟩,⟨(R Z1655 u94 94),(R Z5457 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u48 Z2349 48),Z6185,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3259 127),Z6941,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4830,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1836 40),Z5679,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2551 49),Z6456,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,(R Z7096 u94 94),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,Z7132,(R u1 Z18 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4858,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1899,Z5719,Z1899,Z1899⟩,⟨Z2655,(R Z6530 u94 94),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z226 65),Z3795,Z7282,(R u65 Z226 65)⟩,⟨Z1254,(R Z4992 u76 76),Z1254,Z1254⟩,⟨(R u40 Z2049 40),(R Z5821 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2956 113),(R Z6738 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4318,(R Z7584 u94 94),(R u65 Z449 65)⟩,⟨(R u84 Z1438 84),Z5136,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2246,(R Z6058 u94 94),Z2246,Z2246⟩,⟨(R u63 Z3139 63),(R Z6873 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z694,Z4698,Z7740,Z694⟩,⟨(R Z1760 u106 106),Z5596,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6244,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3316 u112 112),(R Z6987 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7173,(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4877,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u40 Z1926 40),Z5753,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2744 113),Z6580,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z277,Z3858,Z7342,Z277⟩,⟨(R u90 Z1318 90),(R Z5013 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2131 u106 106),(R Z5850 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,(R Z6763 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z491 90),Z4466,(R Z7639 u94 94),(R u90 Z491 90)⟩,⟨(R u22 Z1502 22),Z5157,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6106,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u54 Z3194 54),(R Z6898 u116 116),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4746 u76 76),Z7808,(R Z723 u94 94)⟩,⟨Z1799,Z5624,Z1799,Z1799⟩,⟨(R u49 Z2518 49),(R Z6306 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,Z7026,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z7226,Z88⟩,⟨(R u54 (R u22 Z1085 22) 54),Z4902,(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨Z1955,(R Z5772 u106 106),Z1955,Z1955⟩,⟨(R u127 Z2837 127),Z6660,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3915,(R Z7389 u116 116),(R u15 Z315 15)⟩,⟨Z1349,(R Z5031 u76 76),Z1349,Z1349⟩,⟨Z2149,(R Z5964 u68 68),Z2149,Z2149⟩,⟨(R u127 Z3061 127),(R Z6812 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z569,Z4534,Z7678,Z569⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5186,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2326,Z6156,Z2326,Z2326⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6919,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4800,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1824 40),Z5658,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2538 113),Z6410,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,Z7052,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3741,Z7248,(R Z162 u20 20)⟩,⟨(R u88 Z1162 88),(R Z4954 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2024 u104 104),(R Z5796 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6716 u68 68),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4074 u76 76),(R (R Z7441 u94 94) u116 116),(R u40 Z371 40)⟩,⟨Z1400,(R Z5056 u76 76),Z1400,Z1400⟩,⟨(R Z2214 u47 47),(R Z6008 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3100,(R (R Z6833 u68 68) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z647 79),(R Z4593 u106 106),(R (R Z7702 u94 94) u116 116),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5473,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2355,Z6194,Z2355,Z2355⟩,⟨Z3264,Z6959,Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4836,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5691 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2593 u116 116) u118 118),Z6472,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3528,Z7108,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7142 u116 116),(R u65 Z22 65)⟩,⟨Z917,Z4863,Z917,Z917⟩,⟨Z1906,(R Z5725 u106 106),Z1906,Z1906⟩,⟨(R Z2670 u20 20),Z6538,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,(R Z7287 u116 116),(R u65 Z237 65)⟩,⟨(R Z1260 u26 26),(R Z4999 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2084,Z5829,Z2084,Z2084⟩,⟨Z2968,(R Z6747 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z459,Z4338,(R Z7602 u116 116),Z459⟩,⟨Z1468,Z5140,Z1468,Z1468⟩,⟨Z2251,Z6068,Z2251,Z2251⟩,⟨(R u127 Z3153 127),(R Z6880 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z702,Z4724,Z7755,Z702⟩,⟨Z1765,(R Z5601 u106 106),Z1765,Z1765⟩,⟨(R Z2399 u106 106),Z6256,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3320,Z6993,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7183,(R u1 Z40 1)⟩,⟨Z1063,Z4882,Z1063,Z1063⟩,⟨Z1931,Z5758,Z1931,Z1931⟩,⟨(R u54 (R u22 Z2757 22) 54),(R Z6592 u116 116),(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩⟩,⟨⟨Z288,Z3864,(R Z7347 u94 94),Z288⟩,⟨(R u90 Z1328 90),(R Z5018 u76 76),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2137,Z5860,Z2137,Z2137⟩,⟨(R Z3012 u106 106),(R Z6774 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z513 15),Z4482,Z7644,(R u15 Z513 15)⟩,⟨(R u22 Z1509 22),Z5162,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6120,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3209,Z6904,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),Z4753,(R Z7837 u116 116),(R u15 Z732 15)⟩,⟨Z1809,Z5631,Z1809,Z1809⟩,⟨(R u113 Z2526 113),Z6314,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R Z7031 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,Z7233,(R u1 Z100 1)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R Z4909 u76 76),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5778,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z6672,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4006,Z7424,(R u79 Z328 79)⟩,⟨Z1366,(R (R Z5036 u76 76) u106 106),Z1366,Z1366⟩,⟨Z2153,(R Z5980 u68 68),Z2153,Z2153⟩,⟨Z3071,(R Z6817 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z585,Z4550,Z7684,Z585⟩,⟨(R Z1627 u24 24),Z5431,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨(R u127 Z3251 127),Z6926,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4806 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1828,Z5664,Z1828,Z1828⟩,⟨(R u49 Z2543 49),Z6432,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,Z7062,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3760,Z7253,(R Z167 u20 20)⟩,⟨Z1181,(R (R Z4959 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2029,(R Z5801 u106 106),Z2029,Z2029⟩,⟨(R u49 Z2926 49),(R Z6721 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,(R (R Z4094 u76 76) u106 106),(R Z7450 u116 116),Z406⟩,⟨(R (R Z1415 u20 20) u26 26),Z5101,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2223,(R (R Z6020 u68 68) u116 116),Z2223,Z2223⟩,⟨Z3113,(R (R Z6838 u68 68) u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z658 79),(R Z4621 u106 106),(R (R Z7709 u94 94) u116 116),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5486,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2360 48),Z6202,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3269 63),Z6970,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4844,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5706,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2597 49),(R Z6482 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z7114,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,(R Z7120 u94 94),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4850,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,Z5711,Z1885,Z1885⟩,⟨(R u49 Z2610 49),(R Z6500 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3767,Z7264,(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4980 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z2040 40),Z5810,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2940 113),(R Z6727 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4118 u76 76),(R Z7567 u94 94),(R u1 Z426 1)⟩,⟨(R u90 Z1424 90),Z5124,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨(R Z3122 u116 116),(R Z6847 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z682,(R Z4652 u106 106),(R (R Z7724 u94 94) u116 116),Z682⟩,⟨Z1736,(R Z5493 u106 106),Z1736,Z1736⟩,⟨Z2365,(R Z6221 u116 116),Z2365,Z2365⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6976,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,Z7162,(R u65 Z27 65)⟩,⟨(R u84 Z950 84),(R Z4869 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1918,(R Z5735 u106 106),Z1918,Z1918⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6552,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨(R u22 Z259 22),Z3830,Z7302,(R u22 Z259 22)⟩,⟨(R u90 Z1268 90),(R Z5004 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2104,(R Z5838 u106 106),Z2104,Z2104⟩,⟨(R Z2988 u26 26),(R Z6754 u68 68),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z472,Z4366,Z7629,Z472⟩,⟨Z1491,Z5148,Z1491,Z1491⟩,⟨Z2257,Z6084,Z2257,Z2257⟩,⟨(R u127 Z3165 127),Z6888,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,(R Z4739 u76 76),Z7762,Z712⟩,⟨Z1786,Z5609,Z1786,Z1786⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6280,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3326,Z7004,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z7193,(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),Z4889,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1937 40),Z5763,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u54 (R u22 Z2771 22) 54),Z6616,(R u54 (R u22 Z2771 22) 54),(R u54 (R u22 Z2771 22) 54)⟩⟩,⟨⟨(R Z297 u86 86),Z3879,Z7356,(R Z297 u86 86)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z5023 u76 76),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2142,Z5872,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6784 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4506,Z7651,(R u15 Z531 15)⟩,⟨(R u22 Z1520 22),Z5171,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2302,Z6130,Z2302,Z2302⟩,⟨(R (R Z3227 u94 94) u118 118),Z6909,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4760,(R Z7847 u116 116),(R u79 Z743 79)⟩,⟨Z1815,Z5644,Z1815,Z1815⟩,⟨(R u113 Z2531 113),Z6330,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z7043,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R Z7239 u94 94),(R u65 Z127 65)⟩,⟨(R Z1151 u24 24),(R (R Z4914 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1977,Z5787,Z1977,Z1977⟩,⟨Z2859,Z6698,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z4030,(R Z7431 u116 116),(R u79 Z343 79)⟩,⟨Z1387,(R Z5044 u76 76),Z1387,Z1387⟩,⟨Z2158,(R Z5990 u68 68),Z2158,Z2158⟩,⟨Z3091,(R Z6824 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z621 15),Z4568,(R Z7692 u94 94),(R u15 Z621 15)⟩,⟨(R u88 Z1649 88),(R Z5447 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2345,Z6176,Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R Z6935 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4826,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1833,(R Z5673 u106 106),Z1833,Z1833⟩,⟨(R u54 (R u49 Z2548 49) 54),(R Z6450 u94 94),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3495,Z7077,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R (R Z7125 u94 94) u116 116),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4854,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,Z5716,Z1892,Z1892⟩,⟨(R u113 Z2635 113),(R Z6520 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,Z7278,(R u1 Z213 1)⟩,⟨Z1235,(R Z4988 u76 76),Z1235,Z1235⟩,⟨(R u40 Z2046 40),(R Z5817 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2952 113),(R Z6733 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4170,(R Z7579 u94 94),(R u65 Z441 65)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5129,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u48 Z2243 48),Z6044,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3128 63),(R Z6858 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,(R Z4665 u106 106),(R (R Z7731 u94 94) u116 116),Z691⟩,⟨Z1754,Z5507,Z1754,Z1754⟩,⟨Z2383,Z6232,Z2383,Z2383⟩,⟨(R u127 Z3295 127),Z6981,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R Z7167 u116 116),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4874,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1923,Z5750,Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6568,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3848,Z7338,(R u22 Z267 22)⟩,⟨Z1287,(R Z5010 u76 76),Z1287,Z1287⟩,⟨Z2122,(R Z5844 u106 106),Z2122,Z2122⟩,⟨Z2992,(R Z6759 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R Z483 u26 26),Z4432,(R Z7635 u94 94),(R Z483 u26 26)⟩,⟨(R Z1496 u94 94),Z5154,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2261 48),Z6100,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u54 Z3185 54),Z6893,(R u54 Z3185 54),(R u54 Z3185 54)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4743 u76 76),Z7771,(R Z720 u94 94)⟩,⟨Z1796,(R Z5618 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2511 49),Z6292,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,Z7012,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R Z7199 u116 116),(R u65 Z69 65)⟩,⟨(R u22 Z1081 22),Z4896,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u54 Z1941 54),(R Z5768 u106 106),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u63 Z2815 63),Z6628,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,Z7372,(R u15 Z308 15)⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z5028 u76 76),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2146,(R Z5958 u68 68),Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R (R Z6807 u68 68) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4522,Z7662,(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2317 u47 47),Z6146,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3233 63),(R Z6914 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4765,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1821,Z5653,Z1821,Z1821⟩,⟨(R u113 Z2535 113),(R Z6340 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,Z7048,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3735,(R Z7244 u94 94),(R Z139 u68 68)⟩,⟨(R u88 Z1158 88),(R Z4919 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1983 40),Z5793,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u54 (R u40 Z2871 40) 54),(R Z6713 u68 68),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩⟩,⟨⟨Z353,Z4044,(R Z7438 u94 94),Z353⟩,⟨Z1392,(R Z5050 u76 76),Z1392,Z1392⟩,⟨Z2203,(R Z5998 u68 68),Z2203,Z2203⟩,⟨Z3095,(R (R Z6829 u68 68) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z634 15),Z4586,(R Z7697 u94 94),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5464,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2350 48),Z6188,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3260 127),Z6942,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4831 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1837 40),Z5685,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2575 113),Z6460,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3503,Z7102,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3587,Z7133,(R u65 Z19 65)⟩,⟨(R u90 (R u84 Z904 84) 90),Z4859,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1900,Z5722,Z1900,Z1900⟩,⟨Z2664,(R Z6532 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z227 65),Z3797,Z7283,(R u65 Z227 65)⟩,⟨(R Z1256 u26 26),(R Z4993 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5822 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2958 113),(R Z6742 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4322,(R (R Z7585 u94 94) u116 116),(R u65 Z450 65)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u48 Z2247 48),(R Z6060 u94 94),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3140 63),(R Z6874 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,Z4706,Z7744,Z695⟩,⟨Z1761,Z5598,Z1761,Z1761⟩,⟨(R (R Z2396 u106 106) u112 112),Z6246,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3317,(R Z6988 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z7177 u94 94),(R u1 Z37 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4878,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u54 (R u40 Z1927 40) 54),(R Z5754 u106 106),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u113 Z2745 113),Z6584,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z282,Z3860,(R Z7343 u94 94),Z282⟩,⟨(R u90 Z1322 90),(R (R Z5014 u76 76) u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2133 u106 106),(R Z5851 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u90 Z3004 90),(R Z6764 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4470,(R (R Z7640 u94 94) u116 116),(R u90 Z502 90)⟩,⟨Z1503,(R Z5158 u106 106),Z1503,Z1503⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6108,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u54 Z3195 54),Z6900,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4748 u76 76),(R Z7809 u116 116),(R u15 Z726 15)⟩,⟨Z1800,(R Z5625 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2520 49),(R Z6308 u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3359,Z7027,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R Z7227 u94 94),(R u1 Z90 1)⟩,⟨(R u54 (R u22 Z1086 22) 54),Z4903,(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z1957,(R Z5773 u106 106),Z1957,Z1957⟩,⟨(R u127 Z2840 127),(R Z6662 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3927,(R Z7412 u94 94),(R u15 Z317 15)⟩,⟨Z1355,(R Z5033 u76 76),Z1355,Z1355⟩,⟨Z2150,(R Z5966 u68 68),Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R Z6813 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,Z4542,(R Z7679 u116 116),Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5190,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2329,(R Z6158 u116 116),Z2329,Z2329⟩,⟨(R u127 Z3248 127),Z6920,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4801,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1825 40),Z5660,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2540 113),Z6416,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,Z7056,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3756,Z7249,(R Z164 u20 20)⟩,⟨Z1167,(R Z4955 u76 76),Z1167,Z1167⟩,⟨(R Z2025 u104 104),(R Z5797 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,(R Z6718 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z382 88),(R Z4078 u76 76),(R Z7443 u94 94),(R u88 Z382 88)⟩,⟨Z1401,Z5092,Z1401,Z1401⟩,⟨(R Z2215 u47 47),(R Z6012 u68 68),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3101,(R (R Z6834 u68 68) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z648 79),(R Z4594 u106 106),(R Z7704 u94 94),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2357,Z6196,Z2357,Z2357⟩,⟨(R u63 Z3265 63),(R Z6960 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4837,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5700,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2594,Z6474,Z2594,Z2594⟩,⟨Z3531,Z7109,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,Z7151,(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z4865,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,Z5729,Z1911,Z1911⟩,⟨(R Z2671 u20 20),Z6540,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3811,Z7289,(R u65 Z238 65)⟩,⟨(R u90 Z1262 90),(R Z5000 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2086,Z5831,Z2086,Z2086⟩,⟨Z2971,(R Z6748 u68 68),Z2971,Z2971⟩⟩,⟨⟨Z460,(R Z4342 u106 106),Z7604,Z460⟩,⟨Z1469,(R Z5141 u106 106),Z1469,Z1469⟩,⟨Z2252,Z6072,Z2252,Z2252⟩,⟨(R u127 Z3154 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z704,Z4726,(R Z7756 u116 116),Z704⟩,⟨Z1774,Z5602,Z1774,Z1774⟩,⟨(R (R Z2400 u106 106) u112 112),Z6260,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3321,Z6996,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z7185 u116 116),(R u1 Z41 1)⟩,⟨Z1064,(R Z4884 u106 106),Z1064,Z1064⟩,⟨(R u54 Z1932 54),Z5759,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 (R u22 Z2762 22) 54),Z6600,(R u54 (R u22 Z2762 22) 54),(R u54 (R u22 Z2762 22) 54)⟩⟩,⟨⟨Z291,Z3866,(R Z7348 u94 94),Z291⟩,⟨(R u90 Z1329 90),(R Z5019 u76 76),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2138,Z5861,Z2138,Z2138⟩,⟨Z3018,(R Z6780 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z517 15),(R Z4486 u106 106),Z7646,(R u15 Z517 15)⟩,⟨Z1510,Z5163,Z1510,Z1510⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6122,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3215,Z6905,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z733 15),Z4755,Z7839,(R u15 Z733 15)⟩,⟨Z1810,(R Z5633 u106 106),Z1810,Z1810⟩,⟨(R u113 Z2527 113),Z6316,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R Z7035 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3704,Z7234,(R u1 Z101 1)⟩,⟨(R u54 (R u22 Z1096 22) 54),(R Z4910 u76 76),(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨(R Z1972 u104 104),Z5780,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2849 127),Z6676,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4008,Z7425,(R u79 Z331 79)⟩,⟨Z1370,(R (R Z5037 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2154,(R Z5982 u68 68),Z2154,Z2154⟩,⟨Z3085,(R (R Z6818 u68 68) u94 94),Z3085,Z3085⟩⟩,⟨⟨Z588,Z4554,(R Z7686 u116 116),Z588⟩,⟨(R Z1628 u24 24),Z5432,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2341,Z6169,Z2341,Z2341⟩,⟨(R u127 Z3252 127),Z6927,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4808,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1829 40),Z5669,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2544 49),Z6436,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,Z7067,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3762,(R Z7254 u116 116),Z194⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4963 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5804,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u49 Z2927 49),(R Z6722 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4096 u76 76) u106 106),(R Z7458 u116 116),(R u1 Z408 1)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5116,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2224,(R Z6026 u68 68),Z2224,Z2224⟩,⟨(R Z3118 u116 116),(R Z6839 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4622 u106 106),(R Z7719 u94 94),(R u79 Z659 79)⟩,⟨Z1712,(R Z5488 u106 106),Z1712,Z1712⟩,⟨(R u48 Z2361 48),Z6204,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6971 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4846,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5707,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2598 49),(R Z6484 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R Z7115 u116 116),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7122 u94 94),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4851,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1886,Z5712,Z1886,Z1886⟩,⟨(R u113 Z2632 113),(R Z6504 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3769,Z7267,(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4981 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5814,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u113 Z2943 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4130,Z7573,(R u65 Z434 65)⟩,⟨(R u84 Z1425 84),Z5125,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2240,Z6036,Z2240,Z2240⟩,⟨(R Z3123 u116 116),(R Z6851 u68 68),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z688,(R Z4653 u106 106),(R Z7726 u94 94),Z688⟩,⟨Z1737,Z5496,Z1737,Z1737⟩,⟨Z2366,(R Z6222 u116 116),Z2366,Z2366⟩,⟨(R u127 Z3291 127),Z6977,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,Z7163,(R u65 Z28 65)⟩,⟨(R u84 Z951 84),Z4870,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1919,(R Z5736 u106 106),Z1919,Z1919⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z6558 u116 116),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨(R u22 Z261 22),Z3842,Z7331,(R u22 Z261 22)⟩,⟨Z1273,(R (R Z5005 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2107,(R Z5840 u106 106),Z2107,Z2107⟩,⟨(R Z2989 u26 26),(R Z6755 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z474,Z4422,(R Z7631 u116 116),Z474⟩,⟨Z1493,Z5149,Z1493,Z1493⟩,⟨Z2258,Z6088,Z2258,Z2258⟩,⟨(R u127 Z3166 127),Z6889,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,(R Z4740 u76 76),(R Z7763 u116 116),Z715⟩,⟨Z1787,Z5614,Z1787,Z1787⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6282 u116 116),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3327,(R Z7006 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7194,(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),Z4891,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u54 (R u40 Z1938 40) 54),Z5765,(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u54 (R u22 Z2773 22) 54),(R Z6618 u116 116),(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩⟩,⟨⟨(R Z298 u86 86),Z3880,Z7357,(R Z298 u86 86)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5024 u76 76),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2143,(R Z5942 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3045 127),(R Z6785 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4510,Z7655,(R u79 Z550 79)⟩,⟨Z1553,(R Z5173 u106 106),Z1553,Z1553⟩,⟨Z2312,Z6132,Z2312,Z2312⟩,⟨(R (R Z3228 u94 94) u118 118),Z6911,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4761 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z5650,Z1817,Z1817⟩,⟨(R u113 Z2532 113),Z6332,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,Z7044,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z7240 u94 94),(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R Z4915 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1978 40),Z5788,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u54 (R u40 Z2862 40) 54),Z6700,(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩⟩,⟨⟨(R u79 Z344 79),Z4032,Z7433,(R u79 Z344 79)⟩,⟨Z1388,(R Z5045 u76 76),Z1388,Z1388⟩,⟨Z2162,(R Z5992 u68 68),Z2162,Z2162⟩,⟨Z3092,(R Z6825 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z622 15),Z4570,(R Z7693 u94 94),(R u15 Z622 15)⟩,⟨(R u88 Z1650 88),Z5451,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z6936,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4827,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,Z5677,Z1834,Z1834⟩,⟨(R u49 Z2549 49),(R Z6452 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,Z7078,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R Z7127 u94 94),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4856,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,Z5717,Z1894,Z1894⟩,⟨(R u113 Z2636 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,Z7279,(R u65 Z221 65)⟩,⟨Z1247,(R Z4990 u76 76),Z1247,Z1247⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5818 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2953 113),(R Z6736 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4178,(R Z7582 u94 94),(R u65 Z446 65)⟩,⟨(R u90 Z1433 90),Z5130,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2244,Z6052,Z2244,Z2244⟩,⟨(R u63 Z3137 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z692,(R Z4668 u106 106),Z7736,Z692⟩,⟨Z1757,Z5587,Z1757,Z1757⟩,⟨Z2384,Z6234,Z2384,Z2384⟩,⟨(R u127 Z3297 127),(R Z6982 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7169,(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z4875,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,Z5751,Z1924,Z1924⟩,⟨(R u113 Z2739 113),Z6570,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z269,Z3849,Z7339,Z269⟩,⟨(R u90 Z1316 90),(R Z5011 u76 76),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2125,(R Z5845 u106 106),Z2125,Z2125⟩,⟨(R u90 Z2995 90),(R Z6760 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4446,(R Z7637 u94 94),(R Z484 u26 26)⟩,⟨(R Z1497 u94 94),Z5155,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2262,Z6102,Z2262,Z2262⟩,⟨(R u54 Z3186 54),Z6896,(R u54 Z3186 54),(R u54 Z3186 54)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4744 u76 76) u106 106),(R Z7788 u116 116),(R Z721 u94 94)⟩,⟨Z1797,Z5622,Z1797,Z1797⟩,⟨(R u49 Z2514 49),Z6298,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,(R Z7013 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,Z7201,(R u65 Z70 65)⟩,⟨(R u22 Z1082 22),Z4897,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u54 Z1943 54),(R Z5769 u106 106),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u63 Z2826 63),Z6656,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R Z7374 u116 116),(R u15 Z309 15)⟩,⟨Z1341,(R (R Z5029 u76 76) u106 106),Z1341,Z1341⟩,⟨Z2147,(R Z5960 u68 68),Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R Z6809 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4524,Z7663,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5180,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2318 u47 47),Z6148,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3237 63),Z6916,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4766,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1822,Z5654,Z1822,Z1822⟩,⟨(R u113 Z2536 113),Z6346,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,Z7049,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z146,Z3737,(R (R Z7245 u94 94) u116 116),Z146⟩,⟨(R u88 Z1159 88),(R Z4920 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2015,Z5794,Z2015,Z2015⟩,⟨(R u54 (R u40 Z2873 40) 54),(R Z6714 u68 68),(R u54 (R u40 Z2873 40) 54),(R u54 (R u40 Z2873 40) 54)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4062 u76 76),(R Z7439 u94 94),(R u40 Z360 40)⟩,⟨Z1393,(R Z5054 u76 76),Z1393,Z1393⟩,⟨(R Z2211 u47 47),(R Z6000 u68 68),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3096,(R (R Z6830 u68 68) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z645 79),Z4588,(R Z7700 u94 94),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5466 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2351 48),(R Z6190 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3261 127),(R Z6943 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4833,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1838,Z5686,Z1838,Z1838⟩,⟨(R u113 Z2576 113),Z6464,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3505,Z7106,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7134 u116 116),(R u65 Z20 65)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4860,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1901,Z5723,Z1901,Z1901⟩,⟨Z2668,Z6534,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z7284 u116 116),(R u65 Z232 65)⟩,⟨(R Z1257 u26 26),(R Z4994 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u40 Z2053 40),Z5823,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2961,(R Z6744 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z4326,(R Z7587 u94 94),(R u65 Z452 65)⟩,⟨Z1452,Z5138,Z1452,Z1452⟩,⟨(R u48 Z2248 48),Z6062,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3151 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z696,Z4721,(R Z7745 u116 116),Z696⟩,⟨(R Z1762 u106 106),Z5599,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6248,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3318,(R (R Z6989 u94 94) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z7178,(R u1 Z38 1)⟩,⟨Z1023,Z4880,Z1023,Z1023⟩,⟨(R u40 Z1928 40),Z5755,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2750 u118 118),Z6588,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z284,Z3861,(R Z7344 u94 94),Z284⟩,⟨(R u90 Z1323 90),(R Z5015 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2134 u106 106),(R Z5852 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u90 Z3006 90),(R Z6767 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4474,(R Z7642 u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨Z1504,Z5159,Z1504,Z1504⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6110,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u54 Z3197 54),Z6901,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4749 u76 76),Z7833,(R u15 Z728 15)⟩,⟨Z1801,Z5629,Z1801,Z1801⟩,⟨(R u49 Z2524 49),Z6310,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R Z7028 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,Z7228,(R u1 Z91 1)⟩,⟨(R u22 Z1093 22),(R Z4906 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1959,Z5776,Z1959,Z1959⟩,⟨(R u127 Z2841 127),(R Z6664 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3990,Z7422,(R u15 Z318 15)⟩,⟨Z1356,(R Z5034 u76 76),Z1356,Z1356⟩,⟨Z2151,(R Z5968 u68 68),Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R Z6814 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z580,Z4544,Z7681,Z580⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5191,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2330,(R Z6160 u116 116),Z2330,Z2330⟩,⟨(R u127 Z3249 127),(R Z6921 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4804,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1826,Z5661,Z1826,Z1826⟩,⟨Z2541,Z6420,Z2541,Z2541⟩,⟨Z3464,(R Z7057 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3758,Z7251,(R Z165 u20 20)⟩,⟨Z1168,(R Z4956 u76 76),Z1168,Z1168⟩,⟨(R Z2027 u104 104),(R Z5799 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6719 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4084 u76 76),Z7448,(R u88 Z393 88)⟩,⟨Z1404,(R Z5095 u106 106),Z1404,Z1404⟩,⟨Z2217,(R Z6016 u68 68),Z2217,Z2217⟩,⟨Z3109,(R (R Z6835 u68 68) u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z656 79),Z4610,(R Z7707 u94 94),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2358,Z6198,Z2358,Z2358⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6962,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4838,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5701,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2595 49),Z6476,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3536,Z7110,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7158,(R u65 Z24 65)⟩,⟨(R Z941 u20 20),Z4866,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1912,Z5730,Z1912,Z1912⟩,⟨(R Z2672 u20 20),Z6546,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R Z7291 u116 116),(R u65 Z239 65)⟩,⟨(R u90 Z1264 90),(R Z5001 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2087,Z5835,Z2087,Z2087⟩,⟨Z2977,(R Z6749 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z463,Z4350,Z7611,Z463⟩,⟨Z1470,Z5145,Z1470,Z1470⟩,⟨(R u48 Z2253 48),Z6078,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3162 127),Z6884,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,Z4730,Z7758,Z706⟩,⟨Z1782,Z5605,Z1782,Z1782⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6264,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,Z6997,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7190,(R u1 Z42 1)⟩,⟨Z1065,(R Z4886 u106 106),Z1065,Z1065⟩,⟨(R u54 Z1934 54),Z5760,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R u22 Z2766 22) 54),Z6606,(R u54 (R u22 Z2766 22) 54),(R u54 (R u22 Z2766 22) 54)⟩⟩,⟨⟨(R Z294 u86 86),Z3868,(R Z7349 u94 94),(R Z294 u86 86)⟩,⟨(R u90 Z1330 90),(R Z5020 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2139,Z5866,Z2139,Z2139⟩,⟨(R u63 Z3024 63),(R Z6781 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4490,Z7647,(R u15 Z518 15)⟩,⟨(R u22 Z1514 22),Z5164,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2295,Z6124,Z2295,Z2295⟩,⟨(R Z3224 u118 118),(R Z6906 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4757,(R Z7841 u116 116),(R u15 Z735 15)⟩,⟨Z1812,(R Z5635 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2528 113),Z6318,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,Z7038,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3706,(R Z7235 u116 116),(R u1 Z103 1)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4911 u76 76),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5781,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2850 127),(R Z6680 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4012,Z7426,(R u79 Z335 79)⟩,⟨Z1381,(R (R Z5039 u76 76) u106 106),Z1381,Z1381⟩,⟨Z2155,(R Z5984 u68 68),Z2155,Z2155⟩,⟨Z3086,(R Z6819 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z590,Z4560,(R Z7688 u94 94),Z590⟩,⟨Z1629,(R Z5436 u106 106),Z1629,Z1629⟩,⟨Z2342,Z6170,Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z6929 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4810,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1830 40),Z5670,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2545 49),(R Z6438 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,Z7070,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3763,Z7256,(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4964 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5805,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u49 Z2929 49),(R Z6723 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4098 u76 76),Z7463,(R u1 Z411 1)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5118,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2229,(R Z6028 u68 68),Z2229,Z2229⟩,⟨(R Z3119 u116 116),(R Z6842 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z660 79),Z4637,(R (R Z7720 u94 94) u116 116),(R u79 Z660 79)⟩,⟨Z1733,(R Z5489 u106 106),Z1733,Z1733⟩,⟨(R u48 Z2362 48),Z6212,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3271 63),Z6972,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z811,Z4847,Z811,Z811⟩,⟨Z1871,Z5708,Z1871,Z1871⟩,⟨(R u49 Z2606 49),Z6490,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3555,Z7117,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R Z7123 u94 94),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4852 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1887,Z5714,Z1887,Z1887⟩,⟨(R u113 Z2633 113),(R Z6510 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3771,Z7268,(R u1 Z211 1)⟩,⟨(R u88 Z1228 88),(R Z4982 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5815,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2946 113),(R Z6730 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,Z7577,(R u65 Z437 65)⟩,⟨Z1427,Z5127,Z1427,Z1427⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨Z3124,(R (R Z6853 u68 68) u116 116),Z3124,Z3124⟩⟩,⟨⟨Z689,(R Z4654 u106 106),(R (R Z7727 u94 94) u116 116),Z689⟩,⟨Z1750,Z5498,Z1750,Z1750⟩,⟨Z2367,(R Z6224 u116 116),Z2367,Z2367⟩,⟨(R u127 Z3292 127),Z6978,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R Z7164 u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),Z4871,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1920,(R Z5737 u106 106),Z1920,Z1920⟩,⟨(R u49 Z2713 49),(R Z6560 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3843,(R Z7332 u94 94),(R u22 Z263 22)⟩,⟨Z1274,(R Z5006 u76 76),Z1274,Z1274⟩,⟨Z2108,(R Z5841 u106 106),Z2108,Z2108⟩,⟨(R Z2990 u26 26),(R Z6756 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),Z4423,(R Z7633 u94 94),(R Z480 u26 26)⟩,⟨(R Z1494 u94 94),(R Z5150 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 Z2259 48),(R Z6092 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3175,(R Z6890 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R Z718 u94 94),(R Z4741 u76 76),Z7765,(R Z718 u94 94)⟩,⟨Z1788,Z5615,Z1788,Z1788⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6284 u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3328,Z7008,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7197,(R u65 Z67 65)⟩,⟨(R Z1074 u86 86),Z4892,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1939 40),Z5766,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u54 Z2774 54),(R Z6620 u116 116),(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨(R Z299 u86 86),Z3881,Z7361,(R Z299 u86 86)⟩,⟨(R u90 Z1338 90),(R Z5026 u76 76),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2144,(R Z5954 u68 68),Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R Z6788 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4514,Z7656,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2313,Z6136,Z2313,Z2313⟩,⟨(R (R Z3229 u94 94) u118 118),Z6912,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4762,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,Z5651,Z1818,Z1818⟩,⟨(R u113 Z2533 113),Z6336,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,Z7045,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R Z7242 u94 94),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R Z4916 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1980 40),(R Z5789 u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u40 Z2865 40),(R Z6706 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z346 79),Z4038,(R Z7434 u94 94),(R u79 Z346 79)⟩,⟨Z1389,(R Z5046 u76 76),Z1389,Z1389⟩,⟨Z2189,(R Z5994 u68 68),Z2189,Z2189⟩,⟨Z3093,(R (R Z6826 u68 68) u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z632 15),Z4580,(R (R Z7694 u94 94) u116 116),(R u15 Z632 15)⟩,⟨(R u88 Z1652 88),Z5454,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2348,Z6184,Z2348,Z2348⟩,⟨(R u127 Z3258 127),Z6937,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4829,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1835 40),Z5678,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2550 49),Z6454,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,(R Z7079 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,Z7131,(R u1 Z12 1)⟩,⟨Z864,Z4857,Z864,Z864⟩,⟨Z1896,(R Z5718 u106 106),Z1896,Z1896⟩,⟨(R Z2645 u116 116),(R (R Z6524 u94 94) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R Z7280 u116 116),(R u65 Z225 65)⟩,⟨Z1251,(R Z4991 u76 76),Z1251,Z1251⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5820 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2955 113),(R (R Z6737 u68 68) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4186,(R Z7583 u94 94),(R u65 Z447 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5135,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2245,Z6056,Z2245,Z2245⟩,⟨(R u63 Z3138 63),(R Z6862 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z693,(R Z4670 u106 106),(R Z7738 u116 116),Z693⟩,⟨(R Z1759 u106 106),Z5595,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2394,Z6242,Z2394,Z2394⟩,⟨(R u127 Z3299 127),(R Z6983 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7171 u116 116),Z35⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4876 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1925 40),Z5752,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2743 113),Z6572,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3854,(R Z7340 u116 116),Z275⟩,⟨(R u90 Z1317 90),(R Z5012 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2130 u106 106),(R Z5846 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z2998 90),(R (R Z6761 u68 68) u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4460,(R Z7638 u94 94),(R Z485 u26 26)⟩,⟨Z1499,Z5156,Z1499,Z1499⟩,⟨Z2276,Z6104,Z2276,Z2276⟩,⟨(R u54 Z3192 54),Z6897,(R u54 Z3192 54),(R u54 Z3192 54)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4745 u76 76),(R Z7795 u116 116),(R Z722 u94 94)⟩,⟨Z1798,Z5623,Z1798,Z1798⟩,⟨(R u49 Z2515 49),Z6304,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R Z7024 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R Z7216 u94 94),(R u65 Z71 65)⟩,⟨(R u54 (R u22 Z1083 22) 54),Z4901,(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨(R u54 Z1944 54),(R Z5771 u106 106),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u127 Z2834 127),Z6658,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3903,Z7387,(R u15 Z314 15)⟩,⟨Z1343,(R Z5030 u76 76),Z1343,Z1343⟩,⟨Z2148,(R Z5962 u68 68),Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R Z6810 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4526 u106 106),Z7674,(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5184,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2319 u47 47),Z6152,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3238 63),Z6917,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4767,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1823 40),Z5655,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2537 113),Z6348,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z7050 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3739,(R Z7247 u94 94),Z152⟩,⟨(R u88 Z1161 88),(R Z4953 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2016,Z5795,Z2016,Z2016⟩,⟨(R u40 Z2876 40),(R Z6715 u68 68),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4070 u76 76),(R Z7440 u94 94),(R u40 Z366 40)⟩,⟨Z1394,(R Z5055 u76 76),Z1394,Z1394⟩,⟨(R Z2212 u47 47),(R Z6006 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3097,(R (R Z6831 u68 68) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z646 79),Z4590,(R Z7701 u94 94),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5471,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2352 48),(R Z6192 u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3263 127),Z6945,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4835,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1846,(R Z5690 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2577 113),Z6470,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3506,(R Z7107 u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7136,(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R Z4861 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1905,Z5724,Z1905,Z1905⟩,⟨(R Z2669 u20 20),Z6536,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,Z7286,(R u65 Z233 65)⟩,⟨(R Z1259 u26 26),(R (R Z4995 u76 76) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2083,Z5825,Z2083,Z2083⟩,⟨Z2965,(R (R Z6745 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4334,Z7596,Z455⟩,⟨Z1465,Z5139,Z1465,Z1465⟩,⟨(R u48 Z2249 48),Z6064,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3152 127),(R Z6877 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z697,Z4722,Z7754,Z697⟩,⟨(R Z1763 u106 106),Z5600,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2398 u112 112),(R Z6250 u94 94),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3319,(R Z6991 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7179,(R u1 Z39 1)⟩,⟨(R u22 Z1025 22),Z4881,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u54 Z1930 54),Z5756,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 Z2756 54),(R Z6590 u116 116),(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨Z286,Z3863,(R Z7345 u94 94),Z286⟩,⟨(R u90 Z1324 90),(R Z5016 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2135,Z5854,Z2135,Z2135⟩,⟨(R u90 Z3009 90),(R (R Z6768 u68 68) u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z512,Z4478,Z7643,Z512⟩,⟨(R u22 Z1508 22),Z5160,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6112,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3200,Z6902,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),(R Z4750 u76 76),Z7836,(R u15 Z731 15)⟩,⟨Z1808,Z5630,Z1808,Z1808⟩,⟨(R u113 Z2525 113),Z6312,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z7030,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,Z7230,(R u1 Z92 1)⟩,⟨(R u54 (R u22 Z1094 22) 54),(R Z4908 u76 76),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨Z1968,Z5777,Z1968,Z1968⟩,⟨(R u127 Z2846 127),Z6670,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R Z7423 u94 94),(R u15 Z320 15)⟩,⟨Z1364,(R Z5035 u76 76),Z1364,Z1364⟩,⟨Z2152,(R Z5970 u68 68),Z2152,Z2152⟩,⟨Z3068,(R (R Z6815 u68 68) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z581,Z4546,(R Z7682 u116 116),Z581⟩,⟨Z1606,Z5192,Z1606,Z1606⟩,⟨Z2338,Z6166,Z2338,Z2338⟩,⟨(R u127 Z3250 127),Z6923,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4805,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1827,Z5662,Z1827,Z1827⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6428,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3465,Z7058,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3759,Z7252,(R Z166 u20 20)⟩,⟨Z1171,(R Z4958 u76 76),Z1171,Z1171⟩,⟨(R Z2028 u104 104),(R Z5800 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6720 u68 68) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4086 u76 76),Z7449,(R (R Z401 u68 68) u104 104)⟩,⟨Z1413,Z5099,Z1413,Z1413⟩,⟨Z2219,(R (R Z6018 u68 68) u116 116),Z2219,Z2219⟩,⟨Z3110,(R (R (R Z6836 u68 68) u94 94) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z657 79),Z4615,(R Z7708 u94 94),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5481 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2359 48),Z6200,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3268 63),(R Z6968 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4842 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5705,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2596 49),Z6480,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3538,Z7113,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,Z7159,(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z4867,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1913,Z5731,Z1913,Z1913⟩,⟨(R Z2673 u20 20),Z6548,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z244,Z3814,Z7295,Z244⟩,⟨(R u90 Z1265 90),(R Z5002 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2095,Z5836,Z2095,Z2095⟩,⟨Z2986,(R Z6752 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z466,Z4358,(R Z7620 u116 116),Z466⟩,⟨Z1471,Z5146,Z1471,Z1471⟩,⟨(R u48 Z2254 48),Z6080,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3163 127),Z6885,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,(R Z4733 u76 76),Z7759,Z708⟩,⟨Z1783,Z5607,Z1783,Z1783⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6272,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z6998 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R Z7191 u94 94),(R u1 Z43 1)⟩,⟨Z1069,(R Z4887 u106 106),Z1069,Z1069⟩,⟨(R u40 Z1935 40),(R Z5761 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6608,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩⟩,⟨⟨Z295,Z3874,(R (R Z7350 u94 94) u116 116),Z295⟩,⟨(R u90 Z1334 90),(R Z5021 u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2140,Z5867,Z2140,Z2140⟩,⟨(R u63 Z3025 63),(R (R Z6782 u68 68) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4494,Z7648,(R u15 Z519 15)⟩,⟨(R u22 Z1515 22),(R Z5165 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2300,(R Z6126 u94 94),Z2300,Z2300⟩,⟨(R (R Z3225 u94 94) u118 118),Z6907,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4758,(R Z7843 u116 116),(R (R u15 Z741 15) u47 47)⟩,⟨Z1813,(R Z5636 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2529 113),Z6326,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,Z7041,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,Z7237,(R u1 Z104 1)⟩,⟨Z1129,(R Z4912 u76 76),Z1129,Z1129⟩,⟨(R (R Z1974 u104 104) u118 118),Z5782,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),Z6688,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4014,Z7429,(R u79 Z340 79)⟩,⟨Z1382,(R (R Z5040 u76 76) u106 106),Z1382,Z1382⟩,⟨Z2156,(R (R Z5986 u68 68) u94 94),Z2156,Z2156⟩,⟨Z3087,(R Z6820 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z618,(R Z4562 u106 106),(R Z7689 u94 94),Z618⟩,⟨(R Z1630 u24 24),Z5440,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2343,Z6172,Z2343,Z2343⟩,⟨(R u127 Z3254 127),Z6931,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,Z4811,Z758,Z758⟩,⟨(R u40 Z1831 40),Z5671,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u54 (R u49 Z2546 49) 54),(R Z6440 u116 116),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3491,(R Z7071 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3764,Z7260,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4965 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5808,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2930 49),(R Z6725 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4100 u76 76),(R Z7480 u116 116),(R u1 Z414 1)⟩,⟨(R u90 Z1421 90),(R Z5120 u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨Z3120,(R Z6843 u68 68),Z3120,Z3120⟩⟩,⟨⟨Z669,Z4638,(R Z7722 u94 94),Z669⟩,⟨Z1734,(R Z5491 u106 106),Z1734,Z1734⟩,⟨(R u48 Z2363 48),Z6216,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6973,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4848,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,Z5709,Z1873,Z1873⟩,⟨(R u49 Z2607 49),Z6492,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3559,(R Z7118 u94 94),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38936 ok38936)
