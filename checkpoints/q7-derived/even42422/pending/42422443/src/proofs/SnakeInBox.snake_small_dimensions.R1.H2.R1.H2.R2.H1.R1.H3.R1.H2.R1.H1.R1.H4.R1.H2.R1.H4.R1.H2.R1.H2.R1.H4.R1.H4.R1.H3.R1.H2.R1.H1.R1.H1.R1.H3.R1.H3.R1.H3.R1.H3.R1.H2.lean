import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s30322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014320964337722) (lf 8560181064089500958776) (lf 57349)) (node (lf 3154468903) (lf 8855274917277769089064) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430984) (lf 1117009263874179148) (lf 131956429430984) (lf 131956429430984)) (node (lf 14020088513050138345532) (lf 666609715228344332) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9887797112474236461066) (lf 783718697226534928) (lf 945866977925742660) (lf 9887797112474236461066)) (node (lf 35737953558569) (lf 954858784151928878) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549287205854937160) (lf 120952655151112) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3162411) (lf 936825695555420172) (lf 3162411) (lf 3162411))) (node (node (lf 12416458901) (lf 123158724673552) (lf 9003056058540317540434) (lf 12416458901)) (node (lf 1630403) (lf 7822284278442500816950) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1098987168514957382) (lf 1990887) (lf 1990887)) (node (lf 3227987) (lf 8560235087493820203028) (lf 3227987) (lf 3227987))) (node (node (lf 87971266216078) (lf 9297996768450533867548) (lf 87971266216078) (lf 87971266216078)) (node (lf 99740291233317385788735498) (lf 1135012667535753280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 936842186350477320) (lf 7449731119) (lf 7449731119)) (node (lf 107213658325008) (lf 936842186887659562) (lf 107213658325008) (lf 107213658325008)))) (node (node (node (lf 1597587) (lf 1135017070347386952) (lf 990893080339775544) (lf 1597587)) (node (lf 1369155863667130408) (lf 9150485872852442087464) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 133605361344659) (lf 7896161339924160348238) (lf 133605361344659) (lf 133605361344659)) (node (lf 2072801) (lf 7674647252368028483596) (lf 2072801) (lf 2072801))) (node (node (lf 1140957193) (lf 864786790262095888) (lf 120952453791812) (lf 1140957193)) (node (lf 1116998273120780456) (lf 123157516566580) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 120410617757850) (lf 1098955282677751820) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408183) (lf 8560036929110215540756) (lf 3408183) (lf 3408183))) (node (node (lf 14698111123) (lf 1135020364117164048) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 9150539923744552026166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 990907373118521426) (lf 7047274567) (lf 7047274567)) (node (lf 3178845) (lf 8560090982201348735014) (lf 3178845) (lf 3178845))) (node (node (lf 1368103) (lf 123155771916316) (lf 1368103) (lf 1368103)) (node (lf 59929625469003) (lf 9298140903429819285568) (lf 59929625469003) (lf 59929625469003)) (node (lf 16309182643) (lf 1044936275599491080) (lf 16309182643) (lf 16309182643)) (node (lf 927848736091652124) (lf 846774593728774194) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 11208351879) (lf 123159530078243) (lf 891816087560699964) (lf 11208351879)) (node (lf 133053390676114) (lf 1080987067146436648) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133264076869) (lf 8855401042256591503444) (lf 51133264076869) (lf 51133264076869)) (node (lf 3318163) (lf 7453331359479384997900) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 117653515960336) (lf 945864779305205830) (lf 12013723795)) (node (lf 35738222026805) (lf 123158187737140) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890977949) (lf 93464864423978) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522881) (lf 9002839851673342902292) (lf 3522881) (lf 3522881))) (node (node (lf 121506572230805) (lf 1117024657037197328) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964805) (lf 7822320309438543102010) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 828739301008310280) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195245) (lf 91265371242534) (lf 3195245) (lf 3195245))) (node (node (lf 1035927981128999046) (lf 9298239962830412316700) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929432590) (lf 7896134315027861192776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982863588) (lf 5906137096) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 1080971124227833896) (lf 936846584934170674) (lf 1080971124227833896) (lf 1080971124227833896)))) (node (node (node (lf 9597722763) (lf 136354475827320) (lf 103361341489212) (lf 9597722763)) (node (lf 31339772796967) (lf 7084387489496965791790) (lf 31339772796967) (lf 31339772796967)) (node (lf 134154714497172) (lf 9298239994716249522262) (lf 134154714497172) (lf 134154714497172)) (node (lf 3195157) (lf 1098955282677530636) (lf 3195157) (lf 3195157))) (node (node (lf 10537312389) (lf 123157785034768) (lf 9003002010946742485066) (lf 10537312389)) (node (lf 12953559197) (lf 123159127375924) (lf 12953559197) (lf 12953559197)) (node (lf 15101305041) (lf 108858027065412) (lf 15101305041) (lf 15101305041)) (node (lf 3244363) (lf 1044916484390289428) (lf 3244363) (lf 3244363))) (node (node (lf 8117414157133615939724) (lf 9297942725255005323292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933703852041) (lf 9298276008120105762874) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742763) (lf 81369766199304) (lf 7315742763) (lf 7315742763)) (node (lf 3424633) (lf 801734196724121642) (lf 3424633) (lf 3424633))) (node (node (lf 127555698237606) (lf 954855485616848936) (lf 127555698237606) (lf 127555698237606)) (node (lf 62127843418185) (lf 9150566955237920948296) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712114409) (lf 114356457701384) (lf 16712114409) (lf 16712114409)) (node (lf 15033983028) (lf 7748479288848530505784) (lf 15033983028) (lf 15033983028))))) (node (node (node (node (lf 155655) (lf 954870336271843392) (lf 936849883469054008) (lf 155655)) (node (lf 11745411214) (lf 7822284270745919422504) (lf 11745411214) (lf 11745411214)) (node (lf 102158438020456222141603906) (lf 1080981565829988428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980353213) (lf 666609717912698892) (lf 16980353213) (lf 16980353213))) (node (node (lf 10537246853) (lf 864783491727163408) (lf 111057922768964) (lf 10537246853)) (node (lf 66524816023605) (lf 8855392014166615818286) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 666609717040283660) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 945832894810177548) (lf 3326251) (lf 3326251))) (node (node (lf 12349259924) (lf 117653516156944) (lf 1098999263142838360) (lf 12349259924)) (node (lf 42336097181701) (lf 9298023804341949300790) (lf 42336097181701) (lf 42336097181701)) (node (lf 1089999768121016514) (lf 990902975072010314) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3408215) (lf 1098959680724205588) (lf 3408215) (lf 3408215))) (node (node (lf 4362346513) (lf 8043645193033766928412) (lf 4362346513) (lf 4362346513)) (node (lf 129207314768011) (lf 7896161332227578953792) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584194665) (lf 846774590507466760) (lf 7584194665) (lf 7584194665)) (node (lf 109964249595920) (lf 1044928579286925354) (lf 109964249595920) (lf 109964249595920)))) (node (node (node (lf 1409359877) (lf 15033983052) (lf 891816085010546748) (lf 1409359877)) (node (lf 1466419) (lf 1134999473396219944) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 8043744299713359953998) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2040001) (lf 6936804511016068513804) (lf 2040001) (lf 2040001))) (node (node (lf 5435957257) (lf 963865983540641808) (lf 1044956066809086020) (lf 5435957257)) (node (lf 94902964506261946789871642) (lf 900822184887795764) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 936830092729516052) (lf 51133398294557) (lf 51133398294557)) (node (lf 3359035) (lf 7674611227969055965204) (lf 3359035) (lf 3359035))) (node (node (lf 8043618171440365453450) (lf 1117009263874179088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113812943986823) (lf 1117015865104990262) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 120952655151192) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 8560118003799113007142) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952352403462) (lf 8043708243428550230044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 9150666030031676768320) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727597867061) (lf 909830483788398600) (lf 68727597867061) (lf 68727597867061)) (node (lf 123155771580444) (lf 936846584397201458) (lf 123155771580444) (lf 123155771580444)))) (node (node (node (lf 13356032135) (lf 1135023667417153620) (lf 8117477222917199183932) (lf 13356032135)) (node (lf 64325255864371) (lf 9298239969427482083368) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972254741) (lf 1117015867118256212) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 8117414146134136815628) (lf 3227913) (lf 3227913))) (node (node (lf 14161436819) (lf 136347495333904) (lf 1098987168514900038) (lf 14161436819)) (node (lf 68723570860085) (lf 109956263641140) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218709) (lf 97862910935090) (lf 139103322218709) (lf 139103322218709)) (node (lf 3227973) (lf 7674692292762348781588) (lf 3227973) (lf 3227973))) (node (node (lf 88521223348365) (lf 756690502795198492) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874311) (lf 954865381221695546) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803273) (lf 936825693675814920) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342701) (lf 891803992932794406) (lf 3342701) (lf 3342701))) (node (node (lf 2751782921) (lf 7379481348182792060968) (lf 2751782921) (lf 2751782921)) (node (lf 113813078204559) (lf 7896161336625625464904) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982748884) (lf 134148203773960) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 900827139535339566) (lf 945853785531105330) (lf 900827139535339566) (lf 900827139535339566)))) (node (node (node (lf 11476787339) (lf 756690501989793808) (lf 9003002003250161090620) (lf 11476787339)) (node (lf 101717107957927) (lf 864786791067549742) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 9150666044325327929434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375389) (lf 891789699281633292) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 927847081589604368) (lf 1044949469739286608) (lf 1237015)) (node (lf 516155) (lf 1135023662652096564) (lf 516155) (lf 516155)) (node (lf 876645) (lf 6376063044) (lf 876645) (lf 876645)) (node (lf 3391821) (lf 891794095985967124) (lf 3391821) (lf 3391821))) (node (node (lf 778273) (lf 85767007666204) (lf 778273) (lf 778273)) (node (lf 127557309112518) (lf 8043681241621995257920) (lf 127557309112518) (lf 127557309112518)) (node (lf 62129722712141) (lf 765703198936973320) (lf 62129722712141) (lf 62129722712141)) (node (lf 3187075) (lf 828755795830571050) (lf 3187075) (lf 3187075))) (node (node (lf 10994736881380117200906) (lf 1134999473396023336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396716465226540220488) (lf 9150666034429723279432) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 136905574121656) (lf 1098993765584617480) (lf 136905574121656) (lf 136905574121656)) (node (lf 107214598144054) (lf 846777892263657528) (lf 107214598144054) (lf 107214598144054))))) (node (node (node (node (lf 1138821) (lf 1135014321366990912) (lf 945857082723811384) (lf 1138821)) (node (lf 7583686697) (lf 8855301938875533361192) (lf 7583686697) (lf 7583686697)) (node (lf 102158438020456222074355730) (lf 1080983764853276748) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1007727) (lf 7674593209172499939340) (lf 1007727) (lf 1007727))) (node (node (lf 5301985295) (lf 963862685005709328) (lf 1044949469739221060) (lf 5301985295)) (node (lf 106115288719529) (lf 1080987067549089838) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510733439179) (lf 891789698409218060) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326257) (lf 76973062422540) (lf 3326257) (lf 3326257))) (node (node (lf 3959660571) (lf 136347495530512) (lf 1044956067077619804) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 8855337975369133785142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1098989367538212938) (lf 7047258181) (lf 7047258181)) (node (lf 3293529) (lf 9003056024455457079316) (lf 3293529) (lf 3293529))) (node (node (lf 1581217) (lf 9298023790048298139676) (lf 1581217) (lf 1581217)) (node (lf 1053962173196812426) (lf 9298113881832055013440) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175145169) (lf 1044932977064558600) (lf 16175145169) (lf 16175145169)) (node (lf 15033982992) (lf 7305739413381651562546) (lf 15033982992) (lf 15033982992)))) (node (node (node (lf 4630683653) (lf 954876383787122766) (lf 103359999148092) (lf 4630683653)) (node (lf 92487031319405306755432466) (lf 1008922876038512680) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610195) (lf 8855419053356566134862) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461647171776) (lf 7674674273965792755724) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 1812111379) (lf 1135002771930857488) (lf 1099005860212703300) (lf 1812111379)) (node (lf 103916399648923) (lf 1080966172666970164) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556749) (lf 1044916484390510612) (lf 68725718556749) (lf 68725718556749)) (node (lf 3522875) (lf 7674647256766074994708) (lf 3522875) (lf 3522875))) (node (node (lf 51131384569877) (lf 1080981565829988368) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393151111) (lf 864793388137316410) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500754985) (lf 1044956066809110620) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260771) (lf 7453331373773036159014) (lf 3260771) (lf 3260771))) (node (node (lf 100616656707719) (lf 7896161312436369653788) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 954873077803089992) (lf 59928820162573) (lf 59928820162573)) (node (lf 112434528969722038816768052) (lf 990895278289027080) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 1135014318951071772) (lf 1044932977064706098) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 79791760605864921497911300) (lf 1117010368419266646) (lf 936852082492309564) (lf 79791760605864921497911300)) (node (lf 33538930286613) (lf 954858784151732270) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045589) (lf 1008926177660452950) (lf 64327672045589) (lf 64327672045589)) (node (lf 3178765) (lf 891789696731480076) (lf 3178765) (lf 3178765))) (node (node (lf 10182981046450943836164) (lf 100060658843664) (lf 936859780415881290) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 1080973869248479284) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520916) (lf 101161445818424) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3162439) (lf 846758101054357524) (lf 3162439) (lf 3162439))) (node (node (lf 121508719763613) (lf 1008898685977034780) (lf 121508719763613) (lf 121508719763613)) (node (lf 57729259986953) (lf 1008919578711539770) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 76973061799944) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3482023) (lf 8560226090190170095654) (lf 3482023) (lf 3482023))) (node (node (lf 3825541129) (lf 9150368779262130241576) (lf 3825541129) (lf 3825541129)) (node (lf 113813011087502) (lf 9150539933640156676168) (lf 113813011087502) (lf 113813011087502)) (node (lf 2039929) (lf 108858899480584) (lf 2039929) (lf 2039929)) (node (lf 1080971124630487086) (lf 990889781804892210) (lf 1080971124630487086) (lf 1080971124630487086)))) (node (node (node (lf 13624500363) (lf 864776894657298448) (lf 909835981346619460) (lf 13624500363)) (node (lf 101167352135846) (lf 8043645202929371578414) (lf 101167352135846) (lf 101167352135846)) (node (lf 14430126230) (lf 76972189384712) (lf 14430126230) (lf 14430126230)) (node (lf 3359007) (lf 8117477196528920117260) (lf 3359007) (lf 3359007))) (node (node (lf 1499287) (lf 123158187737104) (lf 1044949470007853136) (lf 1499287)) (node (lf 11806208975238779568160) (lf 1080983764853276724) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 7248535620) (lf 942187) (lf 942187)) (node (lf 3490127) (lf 8560199058696801173524) (lf 3490127) (lf 3490127))) (node (node (lf 188431) (lf 1134992876326256668) (lf 188431) (lf 188431)) (node (lf 127557309112518) (lf 9298059838636526469184) (lf 127557309112518) (lf 127557309112518)) (node (lf 110016824881924623630630988) (lf 909818389160312840) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3416479) (lf 8560136020396645777450) (lf 3416479) (lf 3416479))) (node (node (lf 12550758539) (lf 1008906383363850280) (lf 12550758539) (lf 12550758539)) (node (lf 132505178595529) (lf 963883575726948428) (lf 132505178595529) (lf 132505178595529)) (node (lf 2072701) (lf 134148203937800) (lf 2072701) (lf 2072701)) (node (lf 1135014320695902262) (lf 936849882932084792) (lf 1135014320695902262) (lf 1135014320695902262))))) (node (node (node (node (lf 1204359) (lf 963880284506996808) (lf 1044936275599753272) (lf 1204359)) (node (lf 4362412049) (lf 7896107275837910876200) (lf 4362412049) (lf 4362412049)) (node (lf 133605361361107) (lf 138553498501196) (lf 133605361361107) (lf 133605361361107)) (node (lf 909407) (lf 7674611223571009454092) (lf 909407) (lf 909407))) (node (node (lf 13892706439) (lf 1134999473395925008) (lf 990907372917112900) (lf 13892706439)) (node (lf 16711622839) (lf 9298239972726016966702) (lf 16711622839) (lf 16711622839)) (node (lf 120960977617098) (lf 76972190007308) (lf 120960977617098) (lf 120960977617098)) (node (lf 3375413) (lf 1044912086612508684) (lf 3375413) (lf 3375413))) (node (node (lf 10537361547) (lf 981897974504865808) (lf 10537361547) (lf 10537361547)) (node (lf 47834058006599) (lf 1080963973643862070) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 1044949469739343952) (lf 16443580645) (lf 16443580645)) (node (lf 3440987) (lf 8560054953404329705510) (lf 3440987) (lf 3440987))) (node (node (lf 417827) (lf 1008916278163341340) (lf 417827) (lf 417827)) (node (lf 44535388921869) (lf 9150548936441364922432) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679219) (lf 101159633616904) (lf 7852679219) (lf 7852679219)) (node (lf 878301993364799516) (lf 7674692309255023198258) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 1105927) (lf 1117005970372755534) (lf 1098981670956597308) (lf 1105927)) (node (lf 133602945163411) (lf 1008923975550156840) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995624981) (lf 1135030265225117774) (lf 51132995624981) (lf 51132995624981)) (node (lf 3219847) (lf 8560117989505461846028) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 109955995041808) (lf 936857580050448454) (lf 10134659219)) (node (lf 103366643826842) (lf 927847081589604404) (lf 103366643826842) (lf 103366643826842)) (node (lf 12839492372788973043788) (lf 990883183862710310) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3408193) (lf 801722104780570644) (lf 3408193) (lf 3408193))) (node (node (lf 85837127663780156267462668) (lf 1080983764853276688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 8855301948771138011194) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 1099005860212703327) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260777) (lf 846767996659007526) (lf 3260777) (lf 3260777))) (node (node (lf 127005875364007) (lf 1008923974744850460) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468941) (lf 1080973869248512072) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104933028053) (lf 108856349327368) (lf 139104933028053) (lf 139104933028053)) (node (lf 107213658619944) (lf 891810590002561074) (lf 107213658619944) (lf 107213658619944)))) (node (node (node (lf 1138699) (lf 1080983770423492698) (lf 8560235109484052758588) (lf 1138699)) (node (lf 11363464596172608782356) (lf 7084369475098456277038) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 134704470319253) (lf 1080987070233444438) (lf 134704470319253) (lf 134704470319253)) (node (lf 3293453) (lf 76971720081420) (lf 3293453) (lf 3293453))) (node (node (lf 10182981059645553156100) (lf 864793387331960848) (lf 1044946171204403274) (lf 10182981059645553156100)) (node (lf 12953559227) (lf 15033008180) (lf 12953559227) (lf 12953559227)) (node (lf 1135030266232471708) (lf 936852082962071612) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293511) (lf 936830091722784788) (lf 3293511) (lf 3293511))) (node (node (lf 121508719730829) (lf 783712100559470620) (lf 121508719730829) (lf 121508719730829)) (node (lf 57730333745221) (lf 1008923976758116410) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579047833768) (lf 81368424022024) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3309941) (lf 8560280133385698639910) (lf 3309941) (lf 3309941))) (node (node (lf 12416524455) (lf 864783491727261736) (lf 12416524455) (lf 12416524455)) (node (lf 44535523155985) (lf 8855401035659521736776) (lf 44535523155985) (lf 44535523155985)) (node (lf 66527500640313) (lf 1044946171204288520) (lf 66527500640313) (lf 66527500640313)) (node (lf 13086851124) (lf 846777889579302968) (lf 13086851124) (lf 13086851124)))) (node (node (node (lf 42332338626571) (lf 963856087935844368) (lf 1044943972181000260) (lf 42332338626571)) (node (lf 1515577) (lf 9298023799943902789678) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 111057050353672) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211559) (lf 7748569336651822268428) (lf 3211559) (lf 3211559))) (node (node (lf 12282159239) (lf 109956263641104) (lf 115455969394770) (lf 12282159239)) (node (lf 565315) (lf 1117024657037197364) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 108858027212870) (lf 1925349) (lf 1925349)) (node (lf 3260753) (lf 936830093601931284) (lf 3260753) (lf 3260753))) (node (node (lf 1319055) (lf 837755297698627612) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 981890277923455040) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788191944845590604) (lf 1044926379994693640) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408255) (lf 93465736675370) (lf 3408255) (lf 3408255))) (node (node (lf 1400973) (lf 837761894768394280) (lf 1400973) (lf 1400973)) (node (lf 123159329751240) (lf 1135020364117164108) (lf 123159329751240) (lf 123159329751240)) (node (lf 68726792364093) (lf 127550597431304) (lf 68726792364093) (lf 68726792364093)) (node (lf 954870335869190202) (lf 1044936275599589432) (lf 954870335869190202) (lf 954870335869190202)))))) (node (node (node (node (node (lf 90117) (lf 900827140743299136) (lf 7674755362948341383224) (lf 90117)) (node (lf 96218677297294) (lf 9297996775047603634216) (lf 96218677297294) (lf 96218677297294)) (node (lf 1728595) (lf 1135023662652096588) (lf 1728595) (lf 1728595)) (node (lf 14020088509751603462204) (lf 7674512144379207122956) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 9887797112474035109892) (lf 92362466721808) (lf 111056580591684) (lf 9887797112474035109892)) (node (lf 66524816023607) (lf 123156979875886) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900403601495457864) (lf 127550328922120) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195179) (lf 9002947933666353479692) (lf 3195179) (lf 3195179))) (node (node (lf 101165808402580) (lf 1080973869248479248) (lf 1098993765584830546) (lf 101165808402580)) (node (lf 1663171) (lf 1008911881861595190) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 936859779543466058) (lf 1892547) (lf 1892547)) (node (lf 3277139) (lf 945837292856688660) (lf 3277139) (lf 3277139))) (node (node (lf 1318945) (lf 7379562406379015110684) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 8043708263219759530048) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 93464394285064) (lf 1974385) (lf 1974385)) (node (lf 107214061027344) (lf 8560226092389193351210) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 873778601320824964) (lf 116561319460940) (lf 9003002001051137835064) (lf 873778601320824964)) (node (lf 1369155862459121680) (lf 123156577222696) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 8043744303020015894674) (lf 1008922878588649550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072769) (lf 8560090967907697573900) (lf 2072769) (lf 2072769))) (node (node (lf 44531361882121) (lf 900815587817930768) (lf 127550328864836) (lf 44531361882121)) (node (lf 1531963) (lf 1080963973643681844) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 81370236354580) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 747678909252026388) (lf 3424567) (lf 3424567))) (node (node (lf 12550627467) (lf 963886874261880848) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 8043744286519220420662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 1044950569250971730) (lf 7047274535) (lf 7047274535)) (node (lf 3244381) (lf 9002812839971183280166) (lf 3244381) (lf 3244381))) (node (node (lf 88858040197222780681601030) (lf 1080949679992700956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688525) (lf 1080987068757049408) (lf 51132458688525) (lf 51132458688525)) (node (lf 134156727763122) (lf 101162317971464) (lf 134156727763122) (lf 134156727763122)) (node (lf 954870333855924252) (lf 9002857882564526833714) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 13355835527) (lf 123159530987604) (lf 7674755365147364638780) (lf 13355835527)) (node (lf 1089973376620322962) (lf 1117015864165466152) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672078421) (lf 1008926177526235220) (lf 64327672078421) (lf 64327672078421)) (node (lf 3326211) (lf 7674692288364302270476) (lf 3326211) (lf 3326211))) (node (node (lf 14161207443) (lf 119852807651344) (lf 990900775847395398) (lf 14161207443)) (node (lf 35738222026781) (lf 1080969471201902644) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 93465736896554) (lf 139103053766869) (lf 139103053766869)) (node (lf 3547567) (lf 846758098370002964) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186381) (lf 1135039055815114768) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259987013) (lf 1008916280176607290) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 846753699786227720) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244397) (lf 1044926379994939430) (lf 3244397) (lf 3244397))) (node (node (lf 1035927981531652230) (lf 9298275991627431346204) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912858300615) (lf 8043708267617806041160) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982863572) (lf 120952453627912) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 1135014319756378152) (lf 8560226096787239862322) (lf 1135014319756378152) (lf 1135014319756378152)))) (node (node (node (lf 10403029131) (lf 138553499082876) (lf 1098981670956761148) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 1008908582789791790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134155184283796) (lf 1080987070501879898) (lf 134155184283796) (lf 134155184283796)) (node (lf 3277077) (lf 7453376395475658784780) (lf 3277077) (lf 3277077))) (node (node (lf 14295474325) (lf 1080966172666970128) (lf 1044946171472969802) (lf 14295474325)) (node (lf 16980091037) (lf 1080977167783411764) (lf 16980091037) (lf 16980091037)) (node (lf 123709890896033) (lf 111057050353732) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260747) (lf 81371108769812) (lf 3260747) (lf 3260747))) (node (node (lf 8117414155484147122316) (lf 837755296490618908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874249) (lf 900825483691229248) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181262891) (lf 1044916484389896200) (lf 7181262891) (lf 7181262891)) (node (lf 3449251) (lf 7674647268860702900266) (lf 3449251) (lf 3449251))) (node (node (lf 1400875) (lf 981877083783725096) (lf 1400875) (lf 1400875)) (node (lf 44535388905489) (lf 1080987069293920328) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712114361) (lf 1098992666072973320) (lf 16712114361) (lf 16712114361)) (node (lf 131954482479156) (lf 846777890921480248) (lf 131954482479156) (lf 131954482479156))))) (node (node (node (node (lf 155659) (lf 981891934036115520) (lf 8560226100085774745656) (lf 155659)) (node (lf 96218677297294) (lf 7896071247040891846696) (lf 96218677297294) (lf 96218677297294)) (node (lf 102157552558725185994768402) (lf 1117010363385823308) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664395965) (lf 9002677717688710758412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85771370446980) (lf 900812289282998288) (lf 1098989367538040900) (lf 85771370446980)) (node (lf 66524279119913) (lf 1008923975952810030) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398278219) (lf 747674510333100044) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178801) (lf 9002956940865608237068) (lf 3178801) (lf 3178801))) (node (node (lf 12349341846) (lf 119852807847952) (lf 127550597431384) (lf 12349341846)) (node (lf 55530236715013) (lf 900819986133090358) (lf 55530236715013) (lf 55530236715013)) (node (lf 1876069) (lf 1044946171204460618) (lf 1876069) (lf 1876069)) (node (lf 3178841) (lf 8560280123490093989908) (lf 3178841) (lf 3178841))) (node (node (lf 1319069) (lf 1008911880116764700) (lf 1319069) (lf 1319069)) (node (lf 1053962173398212802) (lf 1008922877649125440) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194641) (lf 97861098684424) (lf 7584194641) (lf 7584194641)) (node (lf 13086851088) (lf 1098971775352274986) (lf 13086851088) (lf 13086851088)))) (node (node (node (lf 4630585349) (lf 131954482479180) (lf 909830483788464188) (lf 4630585349)) (node (lf 32439284441139) (lf 7822347321140702724136) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 1008923978100293710) (lf 1744981) (lf 1744981)) (node (lf 1974497) (lf 828739301813977100) (lf 1974497) (lf 1974497))) (node (node (lf 82209907356971112272592904) (lf 123156979630096) (lf 120953527566404) (lf 82209907356971112272592904)) (node (lf 94905178124558541550665770) (lf 102259682132020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605901) (lf 945837291984273428) (lf 68725718605901) (lf 68725718605901)) (node (lf 3391803) (lf 765693307761541140) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 1135023662652096528) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 9150666024534118629430) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 127550328922200) (lf 15638257831) (lf 15638257831)) (node (lf 3514795) (lf 9002839861568947552294) (lf 3514795) (lf 3514795))) (node (node (lf 100617059377319) (lf 1008919576698273820) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 9298239982621621616704) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528305913909) (lf 936852081955274760) (lf 66528305913909) (lf 66528305913909)) (node (lf 123158389817372) (lf 945853783786160178) (lf 123158389817372) (lf 123158389817372)))) (node (node (node (lf 891803995751956615) (lf 981902379597906006) (lf 8560199080687033729084) (lf 891803995751956615)) (node (lf 33538661834773) (lf 9298275998224501112872) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610133) (lf 1135030265627770964) (lf 64327403610133) (lf 64327403610133)) (node (lf 3260681) (lf 8560136003903971360780) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 138546787024912) (lf 1044943972449714246) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 954873077803057204) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 990889780932476978) (lf 123709890928797) (lf 123709890928797)) (node (lf 3260741) (lf 846758099712180244) (lf 3260741) (lf 3260741))) (node (node (lf 103914654638229) (lf 6715371533333206204444) (lf 103914654638229) (lf 103914654638229)) (node (lf 44535120453641) (lf 123157785182266) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803241) (lf 76971719622664) (lf 136905372803241) (lf 136905372803241)) (node (lf 3285391) (lf 7674755353052736733222) (lf 3285391) (lf 3285391))) (node (node (lf 7046766631) (lf 783718699239850024) (lf 7046766631) (lf 7046766631)) (node (lf 114363102478534) (lf 8043735289215570313288) (lf 114363102478534) (lf 114363102478534)) (node (lf 8121147479) (lf 936857579513495560) (lf 8121147479) (lf 8121147479)) (node (lf 107214061273134) (lf 9002956961756329164850) (lf 107214061273134) (lf 107214061273134)))) (node (node (node (lf 13624270987) (lf 783712100156669968) (lf 1044938474891575356) (lf 13624270987)) (node (lf 101717107957911) (lf 7600923345159537033262) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1117024664016584816) (lf 118211661586583) (lf 118211661586583)) (node (lf 3440925) (lf 7674755338759085572108) (lf 3440925) (lf 3440925))) (node (node (lf 5838921751) (lf 954868679756480528) (lf 114356457766992) (lf 5838921751)) (node (lf 516151) (lf 123159664312372) (lf 516151) (lf 516151)) (node (lf 942181) (lf 120952655151172) (lf 942181) (lf 942181)) (node (lf 3457357) (lf 8560181044298291658772) (lf 3457357) (lf 3457357))) (node (node (lf 221207) (lf 927827290380206108) (lf 221207) (lf 221207)) (node (lf 13960290502) (lf 1008916280579260480) (lf 13960290502) (lf 13960290502)) (node (lf 68726792478797) (lf 828753594659684360) (lf 68726792478797) (lf 68726792478797)) (node (lf 3219847) (lf 9002839863767970807850) (lf 3219847) (lf 3219847))) (node (node (lf 12550791339) (lf 7084369471799921393704) (lf 12550791339) (lf 12550791339)) (node (lf 12396576851988690042896) (lf 9298239987019668127816) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389615707) (lf 120952453791752) (lf 8389615707) (lf 8389615707)) (node (lf 123158390030390) (lf 9002857885863061717048) (lf 123158390030390) (lf 123158390030390))))) (node (node (node (node (lf 1204357) (lf 109964249628744) (lf 8117513249515194957880) (lf 1204357)) (node (lf 4362461201) (lf 9150449844055423057960) (lf 4362461201) (lf 4362461201)) (node (lf 120410953392339) (lf 1117012562409111628) (lf 120410953392339) (lf 120410953392339)) (node (lf 1007711) (lf 747674509863337996) (lf 1007711) (lf 1007711))) (node (node (lf 11745222795) (lf 123156576927760) (lf 114356457701444) (lf 11745222795)) (node (lf 12953526455) (lf 1117015864568119342) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439131) (lf 909804096918732812) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162419) (lf 1098955282677694476) (lf 3162419) (lf 3162419))) (node (node (lf 6107144219) (lf 138546787221520) (lf 9003056064037875679324) (lf 6107144219)) (node (lf 97926681115941660810297348) (lf 9150485880549023481910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 945870277333106768) (lf 7852630117) (lf 7852630117)) (node (lf 3342681) (lf 1098959680724369428) (lf 3342681) (lf 3342681))) (node (node (lf 1843361) (lf 900805692481929244) (lf 1843361) (lf 1843361)) (node (lf 8634058124478159274122) (lf 8043744292016778559552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175136976) (lf 97863783038984) (lf 16175136976) (lf 16175136976)) (node (lf 131954482479120) (lf 7674674294856513683506) (lf 131954482479120) (lf 131954482479120)))) (node (node (node (lf 10000375941) (lf 963883583041880142) (lf 990895278289092668) (lf 10000375941)) (node (lf 92487031319406406267060242) (lf 8855392010868080934952) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48933972369429) (lf 9298140911126400680014) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 7748461250260765179916) (lf 3162371) (lf 3162371))) (node (node (lf 3422724115) (lf 100059182432272) (lf 134148204101700) (lf 3422724115)) (node (lf 102816351084699) (lf 1135009369000722484) (lf 102816351084699) (lf 102816351084699)) (node (lf 51132995575837) (lf 81371108990996) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178813) (lf 7748434233061047418900) (lf 3178813) (lf 3178813))) (node (node (lf 51131384569869) (lf 1117010363385823248) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489772093634) (lf 7822284280641524072506) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642313) (lf 120953527591004) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342691) (lf 7674692302657953431590) (lf 3342691) (lf 3342691))) (node (node (lf 127005875314855) (lf 1008922875233206300) (lf 127005875314855) (lf 127005875314855)) (node (lf 59929625468997) (lf 963880277192048712) (lf 59929625468997) (lf 59929625468997)) (node (lf 112434676543674628493180980) (lf 1044938474622779400) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 878297596123529256) (lf 97863783186482) (lf 878297596123529256) (lf 878297596123529256)))) (node (node (node (lf 9740205152082650513412) (lf 1135024766928781398) (lf 8560226102284798001212) (lf 9740205152082650513412)) (node (lf 64325524332597) (lf 123156979679278) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 8855419057754612645974) (lf 64327135043605) (lf 64327135043605)) (node (lf 3195149) (lf 909804095509397516) (lf 3195149) (lf 3195149))) (node (node (lf 10182981059645553156114) (lf 123157516566544) (lf 945866978328461386) (lf 10182981059645553156114)) (node (lf 68723570810909) (lf 1135017065582231604) (lf 68723570810909) (lf 68723570810909)) (node (lf 1008927827197329564) (lf 990893079467360312) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211591) (lf 9002857866071852417044) (lf 3211591) (lf 3211591))) (node (node (lf 103914386137229) (lf 8855193845887406506012) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933703852101) (lf 8855392020763685584954) (lf 48933703852101) (lf 48933703852101)) (node (lf 9150666052579048063144) (lf 747678904554258440) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506545) (lf 936839989206581286) (lf 3506545) (lf 3506545))) (node (node (lf 7046897705) (lf 9297942731852075089960) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 9298113886230101524552) (lf 1712209) (lf 1712209)) (node (lf 66528306077785) (lf 1098987168514752520) (lf 66528306077785) (lf 66528306077785)) (node (lf 107214597963828) (lf 9003001997752602951730) (lf 107214597963828) (lf 107214597963828)))) (node (node (node (lf 7453250302387237781643) (lf 900805692213133328) (lf 936857579513495620) (lf 7453250302387237781643)) (node (lf 101167352135830) (lf 1008911881324724270) (lf 101167352135830) (lf 101167352135830)) (node (lf 14430027926) (lf 81370235961352) (lf 14430027926) (lf 14430027926)) (node (lf 3490079) (lf 8560199054298754662412) (lf 3490079) (lf 3490079))) (node (node (lf 1761431) (lf 1080969471201902608) (lf 9003056057440805912656) (lf 1761431)) (node (lf 12953559225) (lf 131956428636212) (lf 12953559225) (lf 12953559225)) (node (lf 942115) (lf 134148203995204) (lf 942115) (lf 942115)) (node (lf 3178833) (lf 909808495837659156) (lf 3178833) (lf 3178833))) (node (node (lf 86441664369572614215221262) (lf 7084369465202851627036) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15570960585) (lf 927847081589702720) (lf 15570960585) (lf 15570960585)) (node (lf 13429788193594314408036) (lf 945847186716147720) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506557) (lf 936842186350690346) (lf 3506557) (lf 3506557))) (node (node (lf 15772115115) (lf 9150404808059149271080) (lf 15772115115) (lf 15772115115)) (node (lf 132506252353743) (lf 981897974504865868) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727329366109) (lf 1044956066809085960) (lf 68727329366109) (lf 68727329366109)) (node (lf 878307492936286266) (lf 945857082321043512) (lf 878307492936286266) (lf 878307492936286266))))) (node (node (node (node (lf 1597575) (lf 981894683016511560) (lf 101162318233656) (lf 1597575)) (node (lf 7583834153) (lf 8043681228427855724584) (lf 7583834153) (lf 7583834153)) (node (lf 120410819158163) (lf 1117024657037197388) (lf 120410819158163) (lf 120410819158163)) (node (lf 14093861976347205419070) (lf 765688908372852748) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 13892968591) (lf 95661001654288) (lf 1044950569250865220) (lf 13892968591)) (node (lf 12953526441) (lf 864791188308672564) (lf 12953526441) (lf 12953526441)) (node (lf 990912328639266970) (lf 990868890211549196) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424565) (lf 9003056020057410568204) (lf 3424565) (lf 3424565))) (node (node (lf 12550643867) (lf 123159127375888) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768226848834) (lf 1135007169977614390) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908965) (lf 114356457824336) (lf 1908965) (lf 1908965)) (node (lf 3473755) (lf 765703203366191142) (lf 3473755) (lf 3473755))) (node (node (lf 1384581) (lf 8855337961075482624028) (lf 1384581) (lf 1384581)) (node (lf 51132458688581) (lf 9298122889031309770816) (lf 51132458688581) (lf 51132458688581)) (node (lf 7718199347) (lf 891813885987192840) (lf 7718199347) (lf 7718199347)) (node (lf 878307490923020316) (lf 7748479285549995622450) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 2617319431) (lf 1135020368882270286) (lf 7453376421863937851452) (lf 2617319431)) (node (lf 102266796662930) (lf 8855401018067335692328) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327135158341) (lf 9150666037728258162766) (lf 64327135158341) (lf 64327135158341)) (node (lf 3260675) (lf 828739304498331660) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 5100699664) (lf 8560226107782356140102) (lf 10403094675)) (node (lf 103366643761306) (lf 954868679756480564) (lf 103366643761306) (lf 103366643761306)) (node (lf 12839492372788973043740) (lf 1044926379995160614) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3440961) (lf 9002812830075578630164) (lf 3440961) (lf 3440961))) (node (node (lf 85837127663781805736230924) (lf 131956428636176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 9150449853951027707962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487591464) (lf 134148204101727) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309929) (lf 9002857875967457067046) (lf 3309929) (lf 3309929))) (node (node (lf 819750800968704134) (lf 1008926173768138780) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 100344827939109294114947084) (lf 1117002666804346952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905641205973) (lf 111055641018376) (lf 136905641205973) (lf 136905641205973)) (node (lf 927848736896958504) (lf 9002902918560800620594) (lf 927848736896958504) (lf 927848736896958504)))) (node (node (node (lf 2885787659) (lf 1117012567442522202) (lf 9002956967253887303740) (lf 2885787659)) (node (lf 11363716799950966136882) (lf 1008906383766503470) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206549) (lf 1117015867252473942) (lf 134705007206549) (lf 134705007206549)) (node (lf 3326221) (lf 990868890010025996) (lf 3326221) (lf 3326221))) (node (node (lf 10537312403) (lf 900822184887795728) (lf 111057922883658) (lf 10537312403)) (node (lf 12685107357) (lf 131948912148532) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 103360469073980) (lf 778331) (lf 778331)) (node (lf 3342663) (lf 945837291111743508) (lf 3342663) (lf 3342663))) (node (node (lf 6936696433977169445004) (lf 7084333436405832597532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933166948361) (lf 1008926175781404730) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150666052578913616040) (lf 891794094777597960) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3252619) (lf 1044926380263669798) (lf 3252619) (lf 3252619))) (node (node (lf 15637749927) (lf 900812289283096616) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434569) (lf 9298122893429356281928) (lf 62127843434569) (lf 62127843434569)) (node (lf 13872496543863466164280) (lf 111057922768904) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 113262784528436) (lf 7305757431078695960632) (lf 113262784528436) (lf 113262784528436)))) (node (node (node (lf 42333143965709) (lf 123155771523088) (lf 108858899480644) (lf 42333143965709)) (node (lf 35737953558581) (lf 7896107279136445759534) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882121) (lf 114355585286152) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 936825694213242892) (lf 3227943) (lf 3227943))) (node (node (lf 14429642887) (lf 954873077803057168) (lf 1098993765584666706) (lf 14429642887)) (node (lf 581699) (lf 1135039055815114804) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 990900776048754758) (lf 1990885) (lf 1990885)) (node (lf 3342673) (lf 9002947938064399990804) (lf 3342673) (lf 3342673))) (node (node (lf 1269911) (lf 1008908581581832220) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 123158187835456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314358860) (lf 91266713174024) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3506559) (lf 7674737340853250474026) (lf 3506559) (lf 3506559))) (node (node (lf 1548429) (lf 7600896320263237877800) (lf 1548429) (lf 1548429)) (node (lf 131955422773448) (lf 963886874261880908) (lf 131955422773448) (lf 131955422773448)) (node (lf 14020088513050675347548) (lf 1099005860212703240) (lf 14020088513050675347548) (lf 14020088513050675347548)) (node (lf 963877535123947578) (lf 101162318069816) (lf 963877535123947578) (lf 963877535123947578)))))) (node (node (node (node (node (lf 155653) (lf 107215269232704) (lf 8117477220718175928376) (lf 155653)) (node (lf 11745444006) (lf 7379562412976084877352) (lf 11745444006) (lf 11745444006)) (node (lf 50033618231379) (lf 981902372551442508) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549853) (lf 7748299120674179547148) (lf 16980549853) (lf 16980549853))) (node (node (lf 9887797112474236461060) (lf 819747494782369808) (lf 990902974870536260) (lf 9887797112474236461060)) (node (lf 66524279136297) (lf 1080959575597350958) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248486510664) (lf 7248535560) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3244331) (lf 945832893468000268) (lf 3244331) (lf 3244331))) (node (node (lf 10738647188) (lf 1117002666804314128) (lf 1044956066809086040) (lf 10738647188)) (node (lf 1728707) (lf 8855301946572114755638) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 945866978798223434) (lf 1990891) (lf 1990891)) (node (lf 3342675) (lf 9002956945263654748180) (lf 3342675) (lf 3342675))) (node (node (lf 2214830097) (lf 864776895462899740) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 1008919579114192960) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211025) (lf 1044928579017981960) (lf 7584211025) (lf 7584211025)) (node (lf 3489947664) (lf 9002947950159027896362) (lf 3489947664) (lf 3489947664)))) (node (node (node (lf 1089541) (lf 117660831105100) (lf 1044936275868319800) (lf 1089541)) (node (lf 1369155863667130384) (lf 1080956277062467624) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 8929188018558074372242) (lf 8855392031758801862734) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2040049) (lf 801717706734059532) (lf 2040049) (lf 2040049))) (node (node (lf 5435957261) (lf 95662612267024) (lf 7248478276) (lf 5435957261)) (node (lf 33539064487979) (lf 1135007169977434164) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294605) (lf 891794096455729172) (lf 51133398294605) (lf 51133398294605)) (node (lf 3506487) (lf 9002758786880050085908) (lf 3506487) (lf 3506487))) (node (node (lf 14698111115) (lf 123159530078224) (lf 14698111115) (lf 14698111115)) (node (lf 118211393167559) (lf 1008923976489680950) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986798631) (lf 115455969452114) (lf 7986798631) (lf 7986798631)) (node (lf 3277149) (lf 6936804525309719674918) (lf 3277149) (lf 3277149))) (node (node (lf 88859811084653856798556166) (lf 1134992876326453276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710733) (lf 1117015865776078912) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 103358656905224) (lf 2007157) (lf 2007157)) (node (lf 963877533110681628) (lf 891810587452407858) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 11208417415) (lf 1080980471888609364) (lf 7748542341442337062972) (lf 11208417415)) (node (lf 33538930286643) (lf 1135030262674980904) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076821) (lf 8855419056655101018196) (lf 51133264076821) (lf 51133264076821)) (node (lf 3178761) (lf 7748479264659274694668) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 15032811536) (lf 1044943972181147718) (lf 12013756563)) (node (lf 68723839311931) (lf 1116998268757737524) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 1098971775352168490) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178821) (lf 7305757411287486660628) (lf 3178821) (lf 3178821))) (node (node (lf 121506572230797) (lf 1135043453861691408) (lf 121506572230797) (lf 121506572230797)) (node (lf 40136939708425) (lf 8855337977568157040698) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 76970377445384) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260781) (lf 91266713419814) (lf 3260781) (lf 3260781))) (node (node (lf 1384489) (lf 783718697629237288) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 1008919579651063880) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117027414004498644) (lf 127550328700936) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 107214061076526) (lf 936846586276347954) (lf 107214061076526) (lf 107214061076526)))) (node (node (node (lf 11476770955) (lf 1117024662070427760) (lf 8560280145480326545468) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 8855274920576303972398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1117015867520909402) (lf 1761367) (lf 1761367)) (node (lf 3293461) (lf 891789697939456012) (lf 3293461) (lf 3293461))) (node (node (lf 14295408773) (lf 900825483422728208) (lf 9003056054142271029322) (lf 14295408773)) (node (lf 1135012671898730652) (lf 123159530078260) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123709823778976) (lf 114355585286212) (lf 123709823778976) (lf 123709823778976)) (node (lf 3293515) (lf 1098959680724041748) (lf 3293515) (lf 3293515))) (node (node (lf 8117414157133615890572) (lf 864776894657495068) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745161) (lf 7822320312737077985344) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 81371108376584) (lf 15772246187) (lf 15772246187)) (node (lf 3473785) (lf 801734199408476202) (lf 3473785) (lf 3473785))) (node (node (lf 10994520702000933650442) (lf 123156577026088) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62127843418129) (lf 1117015866312949832) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905641238713) (lf 115454627168264) (lf 136905641238713) (lf 136905641238713)) (node (lf 138551552344116) (lf 8117414170323392626744) (lf 138551552344116) (lf 138551552344116))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158390112320) (lf 936849884811231288) (lf 77978150488493595035746308)) (node (lf 4362461225) (lf 8043645199630836695080) (lf 4362461225) (lf 4362461225)) (node (lf 102158438002440724053245970) (lf 1135024762163740748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104597278908) (lf 6936723446222775697420) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 3154255887) (lf 92364077334544) (lf 114355115524164) (lf 3154255887)) (node (lf 66524816023593) (lf 8855401021365870575662) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608357357961242) (lf 828739303625916428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211569) (lf 990868890010189836) (lf 3211569) (lf 3211569))) (node (node (lf 12349341844) (lf 15033008144) (lf 1099005860212703320) (lf 12349341844)) (node (lf 97926681115943860034904130) (lf 7822320307239519846454) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 111057922768959) (lf 7315726437) (lf 7315726437)) (node (lf 3211609) (lf 990873289130475540) (lf 3211609) (lf 3211609))) (node (node (lf 12953329821) (lf 8855301932278463594524) (lf 12953329821) (lf 12953329821)) (node (lf 981897982089117834) (lf 8855392024062220468288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584161873) (lf 891810587452260360) (lf 7584161873) (lf 7584161873)) (node (lf 116561319460880) (lf 6936804531906789441586) (lf 116561319460880) (lf 116561319460880)))) (node (node (node (lf 1409392645) (lf 136352529055820) (lf 936852081955340348) (lf 1409392645)) (node (lf 63225878470707) (lf 8855364989270316662824) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133264076883) (lf 8855401038958056620110) (lf 51133264076883) (lf 51133264076883)) (node (lf 1974465) (lf 7305739392490930634764) (lf 1974465) (lf 1974465))) (node (node (lf 1204243) (lf 1080959575597105168) (lf 1098999263142838340) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 954865381221548084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 81370236518420) (lf 51133398229021) (lf 51133398229021)) (node (lf 3440955) (lf 9002776801278559600660) (lf 3440955) (lf 3440955))) (node (node (lf 33537050976269) (lf 981902372551442448) (lf 33537050976269) (lf 33537050976269)) (node (lf 118210990497927) (lf 9298276005921082507318) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 7248535640) (lf 15503777959) (lf 15503777959)) (node (lf 3162467) (lf 846767993974652966) (lf 3162467) (lf 3162467))) (node (node (lf 96218610196615) (lf 8855364982673246896156) (lf 96218610196615) (lf 96218610196615)) (node (lf 59929625501773) (lf 9298276011418640646208) (lf 59929625501773) (lf 59929625501773)) (node (lf 68727329169461) (lf 945859281344233480) (lf 68727329169461) (lf 68727329169461)) (node (lf 1080971123422527516) (lf 97862441009202) (lf 1080971123422527516) (lf 1080971123422527516)))) (node (node (node (lf 9740061023700435124228) (lf 123159665205334) (lf 909830486070214716) (lf 9740061023700435124228)) (node (lf 64325524299827) (lf 819750793317351470) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 9150666041026793046100) (lf 64327672045637) (lf 64327672045637)) (node (lf 3293449) (lf 846753703007846412) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 864791188308672528) (lf 9003056051943247773766) (lf 1220629)) (node (lf 35738221977629) (lf 963880277192015924) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218653) (lf 97863783407666) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293509) (lf 8117414150532183326740) (lf 3293509) (lf 3293509))) (node (node (lf 121506840682645) (lf 6862945485923151052828) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745223) (lf 1080966172667117626) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789159081) (lf 990868890009567240) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408241) (lf 8560199068592405823526) (lf 3408241) (lf 3408241))) (node (node (lf 31338833174537) (lf 1008901985317273640) (lf 31338833174537) (lf 31338833174537)) (node (lf 114363102478478) (lf 1008922878185996360) (lf 114363102478478) (lf 114363102478478)) (node (lf 8121147447) (lf 108857557303304) (lf 8121147447) (lf 8121147447)) (node (lf 963877534318641198) (lf 97863783350322) (lf 963877534318641198) (lf 963877534318641198)))) (node (node (node (lf 11476885643) (lf 85765396856848) (lf 9003056046445689634876) (lf 11476885643)) (node (lf 101717107859607) (lf 7822284274044454305838) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430126278) (lf 1135039062526099568) (lf 14430126278) (lf 14430126278)) (node (lf 3490077) (lf 7748542315054057996300) (lf 3490077) (lf 3490077))) (node (node (lf 1237139) (lf 963875879145439248) (lf 1098992666073038928) (lf 1237139)) (node (lf 1581121) (lf 1080981565829988404) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 127550328700991) (lf 876647) (lf 876647)) (node (lf 3408207) (lf 891794097328144404) (lf 3408207) (lf 3408207))) (node (node (lf 221199) (lf 123155771719708) (lf 221199) (lf 221199)) (node (lf 127557309112518) (lf 8855337980866691924032) (lf 127557309112518) (lf 127557309112518)) (node (lf 62129722662989) (lf 846767993437601800) (lf 62129722662989) (lf 62129722662989)) (node (lf 3375485) (lf 846770192997908522) (lf 3375485) (lf 3375485))) (node (node (lf 11745452171) (lf 7379517376979811090472) (lf 11745452171) (lf 11745452171)) (node (lf 101553901283135817486237712) (lf 9298276015816687157320) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389615675) (lf 127550328864776) (lf 8389615675) (lf 8389615675)) (node (lf 1080971125167358006) (lf 891813885987291192) (lf 1080971125167358006) (lf 1080971125167358006))))) (node (node (node (node (lf 1597573) (lf 927851487487967304) (lf 9002956965054864048184) (lf 1597573)) (node (lf 7583834159) (lf 9298023796645367906344) (lf 7583834159) (lf 7583834159)) (node (lf 133605092925651) (lf 131956428636236) (lf 133605092925651) (lf 133605092925651)) (node (lf 974959) (lf 8560036924712169029644) (lf 974959) (lf 974959))) (node (node (lf 13892706443) (lf 1080956277062172688) (lf 1098992666072973380) (lf 13892706443)) (node (lf 12416639145) (lf 1135030263077634094) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 936825694683004940) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227955) (lf 8560280119092047478796) (lf 3227955) (lf 3227955))) (node (node (lf 6107389979) (lf 954876376337989648) (lf 1098999263142969436) (lf 6107389979)) (node (lf 97926681115943859833552900) (lf 954863182198439990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 114355585351760) (lf 7315693637) (lf 7315693637)) (node (lf 3359067) (lf 6936741474914936373286) (lf 3359067) (lf 3359067))) (node (node (lf 319523) (lf 7822320292945868685340) (lf 319523) (lf 319523)) (node (lf 44535388921925) (lf 1008923977160769600) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990771) (lf 1098976173398310920) (lf 1990771) (lf 1990771)) (node (lf 138551552344080) (lf 9002839868166017318962) (lf 138551552344080) (lf 138551552344080)))) (node (node (node (lf 1155205) (lf 123159128334414) (lf 1044938474622844988) (lf 1155205)) (node (lf 102816619585683) (lf 9150539916047970631720) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 1080987069696573518) (lf 51132995625029) (lf 51132995625029)) (node (lf 3187075) (lf 828739303156154380) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 102258474123280) (lf 909835982286176326) (lf 5570207763)) (node (lf 846779546229620890) (lf 900825483422728244) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725718556701) (lf 91265841004582) (lf 68725718556701) (lf 68725718556701)) (node (lf 3350935) (lf 801722103438393364) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 1135024762163740688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7896134315035445444742) (lf 8043645209526441345082) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 1098999263142862940) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178857) (lf 8117414160427787976742) (lf 3178857) (lf 3178857))) (node (node (lf 127004935774343) (lf 8855392004271011168284) (lf 127004935774343) (lf 127004935774343)) (node (lf 51132458639373) (lf 981894675969966152) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905641320661) (lf 103361341259784) (lf 136905641320661) (lf 136905641320661)) (node (lf 107213658423336) (lf 1098976173398458418) (lf 107213658423336) (lf 107213658423336)))) (node (node (node (lf 9740205152083120300038) (lf 123159932780579) (lf 936852083834486844) (lf 9740205152083120300038)) (node (lf 64325255864341) (lf 1080959575597154350) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206611) (lf 9150566962934502342742) (lf 134705007206611) (lf 134705007206611)) (node (lf 3244301) (lf 936825693676273676) (lf 3244301) (lf 3244301))) (node (node (lf 10182981059645083369476) (lf 1080963973643681808) (lf 945866979670638666) (lf 10182981059645083369476)) (node (lf 11658900736126696767540) (lf 113254932774964) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1135030266232520860) (lf 1044936275599810616) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3227975) (lf 891794094777991188) (lf 3227975) (lf 3227975))) (node (node (lf 121506572181645) (lf 9150341751067296202780) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874309) (lf 9298113878533520130106) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 801722100888010760) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178869) (lf 1044926379995103270) (lf 3178869) (lf 3178869))) (node (node (lf 7046766601) (lf 819747494782468136) (lf 7046766601) (lf 7046766601)) (node (lf 44535523156041) (lf 8043744296414825070664) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528306077753) (lf 936859778536783880) (lf 66528306077753) (lf 66528306077753)) (node (lf 107214866432052) (lf 9003056040948131495986) (lf 107214866432052) (lf 107214866432052)))) (node (node (node (lf 1155085) (lf 85767007469584) (lf 108857557303364) (lf 1155085)) (node (lf 101167352037526) (lf 8855301942174068244526) (lf 101167352037526) (lf 101167352037526)) (node (lf 118211594469526) (lf 6375899144) (lf 118211594469526) (lf 118211594469526)) (node (lf 3522847) (lf 909804097791148044) (lf 3522847) (lf 3522847))) (node (node (lf 12282159251) (lf 1116998268757737488) (lf 1098992666073202768) (lf 12282159251)) (node (lf 106115490054304) (lf 136354475212852) (lf 106115490054304) (lf 106115490054304)) (node (lf 106994141370981130044981282) (lf 909835982755938374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211601) (lf 9002920916466635718676) (lf 3211601) (lf 3211601))) (node (node (lf 1319067) (lf 7084387479601361141788) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 954868679756578880) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 91265370996744) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3539325) (lf 93464394498090) (lf 3539325) (lf 3539325))) (node (node (lf 1053944579064422538) (lf 7084387486198430908456) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 132506252353737) (lf 123159127375948) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727329366077) (lf 120953527566344) (lf 68727329366077) (lf 68727329366077)) (node (lf 900827140340645946) (lf 101160975892536) (lf 900827140340645946) (lf 900827140340645946))))) (node (node (node (node (lf 1204363) (lf 123158725681224) (lf 1098979471933505592) (lf 1204363)) (node (lf 7583637521) (lf 1008916278968647720) (lf 7583637521) (lf 7583637521)) (node (lf 120410953375891) (lf 1135039055815114828) (lf 120410953375891) (lf 120410953375891)) (node (lf 2072825) (lf 8560054939110678544396) (lf 2072825) (lf 2072825))) (node (node (lf 927837190347636870) (lf 819750793317302288) (lf 115455969345604) (lf 927837190347636870)) (node (lf 16711688377) (lf 900819985864507444) (lf 16711688377) (lf 16711688377)) (node (lf 120960977617050) (lf 1044912086343999500) (lf 120960977617050) (lf 120960977617050)) (node (lf 3506485) (lf 1098955282677858316) (lf 3506485) (lf 3506485))) (node (node (lf 14698127515) (lf 1080977167783411728) (lf 14698127515) (lf 14698127515)) (node (lf 98530627489893313900199942) (lf 1008919578443104310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 1098992666073096272) (lf 2007269) (lf 2007269)) (node (lf 3490139) (lf 6936777503711955402790) (lf 3490139) (lf 3490139))) (node (node (lf 1876137) (lf 9298059818845317169180) (lf 1876137) (lf 1876137)) (node (lf 59928551710789) (lf 1008926176184057920) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 936849882931986440) (lf 16443662547) (lf 16443662547)) (node (lf 900827138327379996) (lf 846774592386596914) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 4764803079) (lf 963886881576763476) (lf 7674737350748855124028) (lf 4764803079)) (node (lf 133053390700723) (lf 1008926174573445160) (lf 133053390700723) (lf 133053390700723)) (node (lf 46734814781461) (lf 9298239990318203011150) (lf 46734814781461) (lf 46734814781461)) (node (lf 3285391) (lf 846753700323491852) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 113254932578320) (lf 936857581392625734) (lf 12013707411)) (node (lf 102816283967642) (lf 963875879145439284) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709890978005) (lf 1098969576328912934) (lf 123709890978005) (lf 123709890978005)) (node (lf 3473729) (lf 828743699860488212) (lf 3473729) (lf 3473729))) (node (node (lf 86322065875085) (lf 136354475212816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 9298023806540972556346) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 666609712007053320) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342697) (lf 909818389160558630) (lf 3342697) (lf 3342697))) (node (node (lf 1035927981531660455) (lf 1080987066341130268) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1695823) (lf 1135017065582264392) (lf 1695823) (lf 1695823)) (node (lf 139104664461525) (lf 114354578554888) (lf 139104664461525) (lf 139104664461525)) (node (lf 963877533915988008) (lf 8560199075189475590194) (lf 963877533915988008) (lf 963877533915988008)))) (node (node (node (lf 5033271307) (lf 1135026965952036954) (lf 990895278289256508) (lf 5033271307)) (node (lf 11363716799950966136852) (lf 8855256906177794457646) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134155184283858) (lf 1135030265761988694) (lf 134155184283858) (lf 134155184283858)) (node (lf 3457297) (lf 1044912086343778316) (lf 3457297) (lf 3457297))) (node (node (lf 14295408787) (lf 102259682131984) (lf 1098989367538155594) (lf 14295408787)) (node (lf 16980091067) (lf 138546787221556) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 990895278490615868) (lf 778327) (lf 778327)) (node (lf 3162443) (lf 81369766592532) (lf 3162443) (lf 3162443))) (node (node (lf 8117288054694580748428) (lf 1008901984511967260) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259970569) (lf 1080987068354396218) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 936830091722391560) (lf 1925227) (lf 1925227)) (node (lf 3375481) (lf 9003056034351061729318) (lf 3375481) (lf 3375481))) (node (node (lf 128105521160359) (lf 92364077432872) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523123217) (lf 1008926176720928840) (lf 44535523123217) (lf 44535523123217)) (node (lf 13872496543863466033208) (lf 114355115524104) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 116561319460916) (lf 7453331383668640809016) (lf 116561319460916) (lf 116561319460916)))) (node (node (node (lf 9887580933094851559428) (lf 1080949679992307728) (lf 1098987168514752580) (lf 9887580933094851559428)) (node (lf 31339772813353) (lf 1008916279371300910) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865737) (lf 115455096930312) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 8117504218126684389388) (lf 3260711) (lf 3260711))) (node (node (lf 14429905047) (lf 963880277192015888) (lf 9003002015344788996178) (lf 14429905047)) (node (lf 614467) (lf 7379562420672666271798) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1044943972181205062) (lf 1876163) (lf 1876163)) (node (lf 3162451) (lf 945837291514511380) (lf 3162451) (lf 3162451))) (node (node (lf 1269903) (lf 8855274910680699322396) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 1080969471202000960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 1098969576328445960) (lf 7584211023) (lf 7584211023)) (node (lf 3539327) (lf 891806190613872682) (lf 3539327) (lf 3539327))) (node (node (lf 12617859212) (lf 7822257249148155150376) (lf 12617859212) (lf 12617859212)) (node (lf 131956429430990) (lf 981901273039798348) (lf 131956429430990) (lf 131956429430990)) (node (lf 14020088513050675347516) (lf 134148204101640) (lf 14020088513050675347516) (lf 14020088513050675347516)) (node (lf 981891933633462330) (lf 1098979471933341752) (lf 981891933633462330) (lf 981891933633462330)))))) (node (node (node (node (node (lf 90119) (lf 927848738507571264) (lf 909828287046959160) (lf 90119)) (node (lf 11745443982) (lf 864783492532666408) (lf 11745443982) (lf 11745443982)) (node (lf 63227757764691) (lf 123159664312396) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980549821) (lf 8559955859918876213260) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537246859) (lf 837761893560287248) (lf 1044946171204288580) (lf 10537246859)) (node (lf 35737953542185) (lf 1008922876441165870) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248486494280) (lf 134148203995144) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3309867) (lf 8560235083095773691916) (lf 3309867) (lf 3309867))) (node (node (lf 101165808402580) (lf 1135017065582231568) (lf 120953527566424) (lf 101165808402580)) (node (lf 46734412161093) (lf 9150449851752004452406) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 111057050468426) (lf 1990851) (lf 1990851)) (node (lf 3359063) (lf 81371108933652) (lf 3359063) (lf 3359063))) (node (node (lf 4362346525) (lf 7822284264148849655836) (lf 4362346525) (lf 4362346525)) (node (lf 129206509461643) (lf 8855365002464456196160) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722695761) (lf 93465736462344) (lf 62129722695761) (lf 62129722695761)) (node (lf 107215269134352) (lf 93465736839210) (lf 107215269134352) (lf 107215269134352)))) (node (node (node (lf 872488965) (lf 119859854393420) (lf 1098979471933669432) (lf 872488965)) (node (lf 1369155863667081232) (lf 1116985074618302504) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 8929206032956583854226) (lf 9298113889528636407886) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2040033) (lf 9002812825677532119052) (lf 2040033) (lf 2040033))) (node (node (lf 2214731785) (lf 954858784151683088) (lf 134148203937860) (lf 2214731785)) (node (lf 33539064487963) (lf 864793387331960884) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605909) (lf 909808494965243924) (lf 68725718605909) (lf 68725718605909)) (node (lf 3277113) (lf 6936741465019331723284) (lf 3277113) (lf 3277113))) (node (node (lf 14698373275) (lf 1080980466318344208) (lf 14698373275) (lf 14698373275)) (node (lf 127007486189767) (lf 1080987068085960758) (lf 127007486189767) (lf 127007486189767)) (node (lf 6912794663) (lf 1098993765584724050) (lf 6912794663) (lf 6912794663)) (node (lf 3293533) (lf 828753596807315494) (lf 3293533) (lf 3293533))) (node (node (lf 88859811120682653817520134) (lf 7896134290838605381660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140421) (lf 1135030264285593664) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727597867093) (lf 891816085010481160) (lf 68727597867093) (lf 68727597867093)) (node (lf 981891931620196380) (lf 909824986230325298) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 13355901063) (lf 1117009268907638868) (lf 909830484728037436) (lf 13355901063)) (node (lf 31339638579221) (lf 9150666016837537234984) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 1080987070099226708) (lf 64327403610181) (lf 64327403610181)) (node (lf 3211529) (lf 846753701665669132) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 131948911951888) (lf 108858899628102) (lf 14161240211)) (node (lf 33539064504349) (lf 1135012667535654964) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766813) (lf 97862910771250) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195205) (lf 7453331363877431509012) (lf 3195205) (lf 3195205))) (node (node (lf 121508719730843) (lf 6420223628153316507676) (lf 121508719730843) (lf 121508719730843)) (node (lf 48933703852103) (lf 9298059835337991585850) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899593) (lf 909804095508938760) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309933) (lf 891803991590617126) (lf 3309933) (lf 3309933))) (node (node (lf 3825541159) (lf 7084333443002902364200) (lf 3825541159) (lf 3825541159)) (node (lf 114912858267791) (lf 8855365006862502707272) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135041812513980628) (lf 7248314376) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 878307492130979886) (lf 9002947954557074407474) (lf 878307492130979886) (lf 878307492130979886)))) (node (node (node (lf 13624254603) (lf 1135043458626453624) (lf 990895279363031100) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 7379562416274619760686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 1135030266030424154) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326229) (lf 8560181039900245147660) (lf 3326229) (lf 3326229))) (node (node (lf 954848892909928580) (lf 105558217064464) (lf 1098989367538319434) (lf 954848892909928580)) (node (lf 532543) (lf 1080980466318344244) (lf 532543) (lf 532543)) (node (lf 843877) (lf 115455096930372) (lf 843877) (lf 843877)) (node (lf 3342667) (lf 7674737328758622568468) (lf 3342667) (lf 3342667))) (node (node (lf 270363) (lf 900805692213329948) (lf 270363) (lf 270363)) (node (lf 128107132035271) (lf 7896107289032050409536) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772237994) (lf 1098959680723648520) (lf 15772237994) (lf 15772237994)) (node (lf 3539321) (lf 9002812842170206535722) (lf 3539321) (lf 3539321))) (node (node (lf 10994736874783047434250) (lf 1080956277062271016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843385361) (lf 1135030264822464584) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712016057) (lf 115455969345544) (lf 16712016057) (lf 16712016057)) (node (lf 878304194132918326) (lf 8560136028093227171896) (lf 878304194132918326) (lf 878304194132918326))))) (node (node (node (node (lf 1106053) (lf 1080971125838446656) (lf 9002947957855609290808) (lf 1106053)) (node (lf 3154452497) (lf 1008911880922071080) (lf 3154452497) (lf 3154452497)) (node (lf 102158438020455122562727954) (lf 123159932780620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1007735) (lf 747674508521160716) (lf 1007735) (lf 1007735))) (node (node (lf 5301739535) (lf 954855485616750608) (lf 990906273405468740) (lf 5301739535)) (node (lf 94300641436780481776877608) (lf 8855419035764380090414) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 104576584825608357357895706) (lf 76972189843468) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244337) (lf 1044912086343942156) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 131948912148496) (lf 134148204101720) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1008916279908171830) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 111057922941002) (lf 7852597349) (lf 7852597349)) (node (lf 3277145) (lf 9003001981259928535060) (lf 3277145) (lf 3277145))) (node (node (lf 15100813469) (lf 9150449837458353291292) (lf 15100813469) (lf 15100813469)) (node (lf 1053955576127045770) (lf 9150539929242110165056) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577312605488510992464) (lf 97862440861704) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 117660831105040) (lf 828760192534904882) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 4630618117) (lf 138551552344140) (lf 945859281344299068) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 9298086847040151207976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369477) (lf 1008926177123582030) (lf 48933972369477) (lf 48933972369477)) (node (lf 1843393) (lf 7453313345080875483148) (lf 1843393) (lf 1843393))) (node (node (lf 1543675923) (lf 1116988373152940048) (lf 127550597431364) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 123157785034804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 990873288258060308) (lf 68725718605853) (lf 68725718605853)) (node (lf 3506491) (lf 801722102096216084) (lf 3506491) (lf 3506491))) (node (node (lf 51129237020685) (lf 123159664312336) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 7379562422871689527354) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 134148203995224) (lf 1908841) (lf 1908841)) (node (lf 3195235) (lf 7305757421183091310630) (lf 3195235) (lf 3195235))) (node (node (lf 127005338443943) (lf 9298086840443081441308) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132727140365) (lf 927851479636213832) (lf 51132727140365) (lf 51132727140365)) (node (lf 112434676557187077582389332) (lf 103359999082504) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 1116999920441557020) (lf 990889780730953778) (lf 1116999920441557020) (lf 1116999920441557020)))) (node (node (node (lf 9740205138888510980100) (lf 1080981571400237142) (lf 9002920938456868274236) (lf 9740205138888510980100)) (node (lf 64324987412501) (lf 864786790262145070) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 9298239993616737894484) (lf 51132995510293) (lf 51132995510293)) (node (lf 3326217) (lf 9002857861673805905932) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 900819985864507408) (lf 8117504252211544850506) (lf 46732801187861)) (node (lf 68723839311925) (lf 123158724673588) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053717661) (lf 101161445654584) (lf 139103053717661) (lf 139103053717661)) (node (lf 3342661) (lf 8560136008302017871892) (lf 3342661) (lf 3342661))) (node (node (lf 121506840682637) (lf 7084306414808068325404) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964745) (lf 1135009369000869946) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835670185) (lf 1044912086343319560) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457393) (lf 909818391442309158) (lf 3457393) (lf 3457393))) (node (node (lf 57727112241161) (lf 8855220874082240544808) (lf 57727112241161) (lf 57727112241161)) (node (lf 114363102445710) (lf 8855392028460266979400) (lf 114363102445710) (lf 114363102445710)) (node (lf 7986667575) (lf 1044943972181000200) (lf 7986667575) (lf 7986667575)) (node (lf 123158389964846) (lf 1098976173398622258) (lf 123158389964846) (lf 123158389964846)))) (node (node (node (lf 13624369291) (lf 837755296490422288) (lf 1098981670956924988) (lf 13624369291)) (node (lf 828762948696850582) (lf 7896071250339426730030) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 118211594469526) (lf 9298276037806919712880) (lf 118211594469526) (lf 118211594469526)) (node (lf 3522845) (lf 909804096448970764) (lf 3522845) (lf 3522845))) (node (node (lf 1237127) (lf 981890277923356688) (lf 990906274479308880) (lf 1237127)) (node (lf 4362575929) (lf 123159932780596) (lf 4362575929) (lf 4362575929)) (node (lf 942183) (lf 127550328922180) (lf 942183) (lf 942183)) (node (lf 3457359) (lf 9002902902068126203924) (lf 3457359) (lf 3457359))) (node (node (lf 778267) (lf 1080949679992504348) (lf 778267) (lf 778267)) (node (lf 15570903238) (lf 9150485886046581620800) (lf 15570903238) (lf 15570903238)) (node (lf 68727060930637) (lf 91264028819464) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391869) (lf 7674692304856976687146) (lf 3391869) (lf 3391869))) (node (node (lf 15772016811) (lf 819747496258879528) (lf 15772016811) (lf 15772016811)) (node (lf 123709085573321) (lf 954876376337989708) (lf 123709085573321) (lf 123709085573321)) (node (lf 8255135803) (lf 7248478216) (lf 8255135803) (lf 8255135803)) (node (lf 1116999922186387510) (lf 909828284765208632) (lf 1116999922186387510) (lf 1116999922186387510))))) (node (node (node (node (lf 1138823) (lf 954873085252239432) (lf 990893079266000952) (lf 1138823)) (node (lf 7583686673) (lf 7822320299542938452008) (lf 7583686673) (lf 7583686673)) (node (lf 118211795902611) (lf 136354475212876) (lf 118211795902611) (lf 118211795902611)) (node (lf 974943) (lf 747674511205515276) (lf 974943) (lf 974943))) (node (node (lf 11745222791) (lf 1116985074618007568) (lf 115454627168324) (lf 11745222791)) (node (lf 136901614297257) (lf 9150666020136072118318) (lf 136901614297257) (lf 136901614297257)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309875) (lf 990868891083964428) (lf 3309875) (lf 3309875))) (node (node (lf 10537361555) (lf 963883575726948368) (lf 1099005860212736104) (lf 10537361555)) (node (lf 1630279) (lf 123157516746806) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 990906273606893648) (lf 7852564549) (lf 7852564549)) (node (lf 3391835) (lf 7674611237864660615206) (lf 3391835) (lf 3391835))) (node (node (lf 352291) (lf 8043681221830785957916) (lf 352291) (lf 352291)) (node (lf 59928820162635) (lf 8855401031261475225664) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852679251) (lf 846777889042399240) (lf 7852679251) (lf 7852679251)) (node (lf 107212853116956) (lf 846774591044419634) (lf 107212853116956) (lf 107212853116956)))) (node (node (node (lf 1220741) (lf 1080977173353726030) (lf 103361341325372) (lf 1220741)) (node (lf 133603213631667) (lf 9298113868637915480104) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 1117015866715603022) (lf 64327672045651) (lf 64327672045651)) (node (lf 3195139) (lf 8117396131735627300876) (lf 3195139) (lf 3195139))) (node (node (lf 5570453523) (lf 105557411659792) (lf 909835983628353606) (lf 5570453523)) (node (lf 103366643826858) (lf 105558217064500) (lf 103366643826858) (lf 103366643826858)) (node (lf 68725718491165) (lf 91265841168422) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375425) (lf 8560090972305744085012) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663781805736280076) (lf 123159932780560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 1008911882130030650) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 127550597431391) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211625) (lf 8560136018197622521894) (lf 3211625) (lf 3211625))) (node (node (lf 100617059360903) (lf 8043744272225569259548) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 123158724706376) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664576213) (lf 1098981670956531720) (lf 139104664576213) (lf 139104664576213)) (node (lf 878304193193394216) (lf 891810588660383794) (lf 878304193193394216) (lf 878304193193394216)))) (node (node (node (lf 9740205152083120300036) (lf 123159933640794) (lf 9002947960054632546364) (lf 9740205152083120300036)) (node (lf 64325524299797) (lf 1135002771930906670) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785941) (lf 9298140915524447191126) (lf 121510330785941) (lf 121510330785941)) (node (lf 3260685) (lf 945832893065232396) (lf 3260685) (lf 3260685))) (node (node (lf 83418980840616371454885892) (lf 1116992771199516688) (lf 9002956974950468698186) (lf 83418980840616371454885892)) (node (lf 11658900734477227950108) (lf 116553870311476) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1135028616763703452) (lf 103360468910140) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3260743) (lf 909808493555908628) (lf 3260743) (lf 3260743))) (node (node (lf 121508719730837) (lf 9297915703657241051164) (lf 121508719730837) (lf 121508719730837)) (node (lf 44535120437257) (lf 8043744288718243676218) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 846758097832804360) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277173) (lf 91266713583654) (lf 3277173) (lf 3277173))) (node (node (lf 57728185999369) (lf 837761893560385576) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434573) (lf 1008923977697640520) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528305946681) (lf 111056580591624) (lf 66528305946681) (lf 66528305946681)) (node (lf 109964249595956) (lf 1098976173398786098) (lf 109964249595956) (lf 109964249595956)))) (node (node (node (lf 15944059559947) (lf 954848888546885648) (lf 990900775847247940) (lf 15944059559947)) (node (lf 100617260679318) (lf 9150449847353957941294) (lf 100617260679318) (lf 100617260679318)) (node (lf 48934106603593) (lf 108858027065352) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162407) (lf 9002920912068589207564) (lf 3162407) (lf 3162407))) (node (node (lf 14429642899) (lf 1135012667535654928) (lf 990907372917162066) (lf 14429642899)) (node (lf 1597507) (lf 138553498501172) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 945864779774967878) (lf 1892581) (lf 1892581)) (node (lf 3244369) (lf 8560226080294565445652) (lf 3244369) (lf 3244369))) (node (node (lf 1319063) (lf 7379535384781250838556) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 963875879145537600) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 990883183660941320) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3383707) (lf 1044928579018194986) (lf 3383707) (lf 3383707))) (node (node (lf 1548459) (lf 7379535391378320605224) (lf 1548459) (lf 1548459)) (node (lf 1080987069898670280) (lf 1117005965339246668) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 68727329235005) (lf 1098999263142838280) (lf 68727329235005) (lf 68727329235005)) (node (lf 927848738104918074) (lf 990893079265837112) (lf 927848738104918074) (lf 927848738104918074))))) (node (node (node (node (lf 1597579) (lf 1080973874818842696) (lf 8560280143281303289912) (lf 1597579)) (node (lf 7583834129) (lf 8855337967672552390696) (lf 7583834129) (lf 7583834129)) (node (lf 133605092909203) (lf 1135043453861691468) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072817) (lf 6789203536828359393292) (lf 2072817) (lf 2072817))) (node (node (lf 1140973577) (lf 837765192095219728) (lf 1098993765584617540) (lf 1140973577)) (node (lf 16711622825) (lf 954863182198259764) (lf 16711622825) (lf 16711622825)) (node (lf 120960977551514) (lf 76973062479884) (lf 120960977551514) (lf 120960977551514)) (node (lf 3359031) (lf 6936723450620822208532) (lf 3359031) (lf 3359031))) (node (node (lf 12550627475) (lf 1117005965339246608) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 8855392018564662329398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 115455096979538) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 801731997700866086) (lf 3539291) (lf 3539291))) (node (node (lf 15302197380) (lf 927827290380402716) (lf 15302197380) (lf 15302197380)) (node (lf 42336231399437) (lf 8855419045659984740416) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662515) (lf 101160975794184) (lf 16443662515) (lf 16443662515)) (node (lf 107212853313564) (lf 8560136024794692288562) (lf 107212853313564) (lf 107212853313564)))) (node (node (node (lf 4765048839) (lf 981901280086278228) (lf 891816086218522684) (lf 4765048839)) (node (lf 133053122240658) (lf 8855419032465845207080) (lf 133053122240658) (lf 133053122240658)) (node (lf 64327135158293) (lf 1008923978502946900) (lf 64327135158293) (lf 64327135158293)) (node (lf 3293443) (lf 7305757406889440149516) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 116553870114832) (lf 9002947965552190685254) (lf 14161191059)) (node (lf 1548349) (lf 981890277923356724) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 93464864260138) (lf 139103322218715) (lf 139103322218715)) (node (lf 3506497) (lf 7748461254658811691028) (lf 3506497) (lf 3506497))) (node (node (lf 103914386186389) (lf 138553498501136) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535120453701) (lf 900822185156345914) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 747674506507681800) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178861) (lf 936839987327434790) (lf 3178861) (lf 3178861))) (node (node (lf 1035923583082487942) (lf 1135030261869674524) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644900102929465358) (lf 7822347338732888768584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298276040563618513108) (lf 115454224400392) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 123158389915688) (lf 9002920932959310135346) (lf 123158389915688) (lf 123158389915688)))) (node (node (node (lf 5033517067) (lf 131956429316208) (lf 1044938474623008828) (lf 5033517067)) (node (lf 1499191) (lf 9150404811357684154414) (lf 1499191) (lf 1499191)) (node (lf 120960574963860) (lf 9150666042126304673878) (lf 120960574963860) (lf 120960574963860)) (node (lf 3178773) (lf 76973062258700) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670547) (lf 954865381221548048) (lf 990902975944425546) (lf 117108525670547)) (node (lf 139100906021021) (lf 981897974504865844) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 103361341546556) (lf 778319) (lf 778319)) (node (lf 3195211) (lf 990873288056537108) (lf 3195211) (lf 3195211))) (node (node (lf 8117414157133615939732) (lf 8855220867485170778140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333810761) (lf 1135030263882940474) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742795) (lf 945837291111350280) (lf 7315742795) (lf 7315742795)) (node (lf 3408249) (lf 1098969576329019430) (lf 3408249) (lf 3408249))) (node (node (lf 15637881001) (lf 927833887449972776) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434513) (lf 8855419050058031251528) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872496543862660726840) (lf 1044949469739221000) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 117660831105076) (lf 7674692312553558081592) (lf 117660831105076) (lf 117660831105076)))) (node (node (node (lf 9887797105876965343236) (lf 1134992876326060048) (lf 936859778536783940) (lf 9887797105876965343236)) (node (lf 66524279136309) (lf 8855337970971087274030) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495457864) (lf 6376062984) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3309863) (lf 8560226075896518934540) (lf 3309863) (lf 3309863))) (node (node (lf 12416376981) (lf 981894675969933328) (lf 1044950569519480914) (lf 12416376981)) (node (lf 680003) (lf 864791189114060854) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 108858899685446) (lf 1925351) (lf 1925351)) (node (lf 3195219) (lf 8117513229723985657876) (lf 3195219) (lf 3195219))) (node (node (lf 1237135) (lf 9150422815860589019164) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 1116998268757835840) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927759) (lf 846770192460890120) (lf 7449927759) (lf 7449927759)) (node (lf 107212852920336) (lf 8560199070791429079082) (lf 107212852920336) (lf 107212852920336))) (node (node (lf 1433647) (lf 1008908582387138600) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 123159530078284) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 14020088513050675216444) (lf 6936642381429482881036) (lf 14020088513050675216444) (lf 14020088513050675216444)) (node (lf 1080971125435793466) (lf 891813887195267128) (lf 1080971125435793466) (lf 1080971125435793466)))))))
set_option maxRecDepth 524288 in
private def p30322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe36181838c87170c0c1c54429860a10a2211c30508450ce61808338a4bf024c2e4433b86020cea19bc301066d0cce1808332866b0c0419a438f86060e3a1c8c3030721109e1828426a2730c0c89c5233860248ca92ec2992459496e28e91b4a4b314642e051bd816608bc8de80d6a4af45140e0852b06dd495605f80b923be46a2929c0310625494606b924fa3920c4a332c7290cca0352926c5190aa6492e28085c0a49303cc08246a38ec61a8a923c1eb0569491607882a10211490e0c58104a483046c0ad523f825a354291ec1bb037a003c27b819ea4771b343ac5219816648628e5d1cb0eb148e60209231037d48de0c9810aa46b01241b75233809214b419d5231812e024c011431385f20c4a917c503003606fa916c0f104e544be091912e9dfb3bf4218844b088e3b6a77ecefd087e10ec76e4efd9dfa114c84b521381e6484a915c43f213148a6229843f213519be361866ea44f04542f784050919489623c8a38a44714ac2ab426f81e209ba3b0c7630ec148866d98d4f025a358a90fc52b0aa539de1ce83b71ced487677290a70866427a90dcf0f215a10f487e521985f200c406a91c90625485e1828460a42b0464043815aa4270cac23952118326041a907c36f06e60f0c19d520d82ea482e0bd81028e67158402d84f503ce1ccc344c6b50d1148260c5817b02bd481e05f8426a40b07ac15b422f833208ba901c433087a3702900c21714ed109618280bf084947fe1828424a3fb1cec326c7290c9947ee0788274a3f314ac0de51f782360582266c4cd080147d62d485fea3e7063417a51f1a3ce47b28f7c46709050c3e17c830ea3db065c02d81e8a3d347a4851835120e947a61ae8345218939c673891e91cb60e7474b51e99ce247a41cd8e5ea3d70d742888312a3d30e84738ce751ce20ecc72951e78d0219428f2c0a5015235028f1c1d5039238528f0cd7b039637e28efc0f308e147762cf82bc87470e8c1cf90aaa3b700bc8e851d982ea05ec08251d78b3e0ada8eac19700be07a28e9c5c30b3a117a8e8c51506291b3639486cca39f05d40bd810aa39b14742e051cb8e5219928e4c6cf0ccf1ad433351c787660ed46a851458a5a45128e2c0cf02691d363b787710e99449604391250082008a8e1c2f90752145418851c18a2617d42bc51bf8b32112c05980d5045e46f6349865ea377112c06a51b980be079a8dbc1ed03de0e42349c7690d2546d601b819e821b084410d88a0821304240bb810ca3670324214426585d609928d8c02b0622013c8d7c6470d8d46b601580271ca946ae0158310a3530c04021809b0675469e13491448473008c07a823904e5469684683b71cf5468e033838ca343047408c838ca33f03cc085519980ce0e3a735ce6b2126466483f4e6b9cd60e7c1ce8e809cd743441db8e6a9bab36f46f0839d1ba9467628c85e50aa5466e089848ea3330e941ce8e54a32f026c1e6519580ce0e428c9c419093946466de8de1076e35228c7d18f21260ed4740518f87660ee472a4e7d9cfa43bc1db908ea31b03c40c882930215462e2f78115055905962d080c9047d058e0b1817502c9462612784530166035a8c3c527007e0c82323c76b0c8d4616019808aa307005c045518180660554045517f8be60ee42bc517d804e0ec4051807ea2f718d436251798aea13d439f87690e5945de2f984510b6545d62af8574a2e715842ba51718bea15da331c18b020d18f6365863d0cc603428b7c3110af245b636487438eb61d0a8b5c5f50b6545a67fa835d1b3d459e07e8272a2cb028403f46dd8dba1da436251638a2e00c42298314a2c303f4238515f8e96198a8aec6dd0ed219428a8c30322a1456e29581dd04db09b42bdc045038115de2bd84e90aed4566080915781fe06028a8c56500e20e3a05cc0bb0172060233bd1510ced449609e8149010e060405c808b004604f40a49124a2ab1cd429c46d98e521b62368c7690db918d631a86d0a2a71b448a8c7690e691bae3a886ea8d031da4340473781e60602381c63d0e0518e631c87368da718e436946418c821a1a372c5790dba1da439f46798ed619e2320c6410dc9453e33c876b0d0545363b486768d2b1a54342c75b0d09452e29185388cbb1d4432e40fb81ee03ec01140f581f203d4011514981de03b40115147823a12728a2c04903812c1e35487770ed927ce05e823e8b9307b410345c38b9213ec2e149eb93d60a2413d828713e527ae4f58b0704fa284a4f5c27f051627aa808d011085a11047f950119fea10d480851438b1a162c8125141817a44fe2cf823ea27b062c89dc0f1021544e608c811d072144de89b9007076e3fba89bc3a5073e3fea807c3b720553e4e89b91391f260934807513984a609147e351379f323f7c1249056a26b05e40be8160a26744cc72683b520cd44ce1db83b31c9144c61a1835d06b23732897c1f10575416e182905b1c9e40e483783b71046209c2028824a253046c15c47c7a252203c3c382170f8d44a689487d104261e4a896c215043e227a895c58b0b1a41aa1edd12d22562edc1ed8bf4a25b30545f183d587c60f5448d512b87c20f5c5e25129842a087c3c15127808244960228180a2470854890c21f115d447e14a80f10211447601980e6a23710bc2208efea2330be4224830e9d1b3a3474883b5220d3a361db83b31d19) (ReplayFast.packedGroup 6 0x24029a9c52d0092070a9a8c3c322a14d3e290831aa69b12448ca437f80be158c1bf534b80ba020a2d8c5d3089616c2121c0c90b42090a9a4c0d5239616c29a3c50d268b16242ba53439586084c52a53418b3e08f2559c2c315654cfe02d8082a67b055499dc067011547b62b091eca67314342c4853ca66f167499ac5190b894cce0aa911c92c725944b182c512e14cc61a88521007a0c82997c52906714cb62eb88c8a657166c05b840ca65304ac1724665845e199434b53278b3a481a992c51d033d4c8e16782f0a6434c8455a82c515514c8616482cf165d4c7e16280eb0b9e08ac13d826505e24c7634f86b6a637140419b9319883e11d298bc5cd045609fc13153158bda18022e4c02324621722944c07b030a04da0d7c207041207bc0d7850881230244944531387fa0dca988c19105e94c3e8d7830ea61b049c24e530b822217b4156530985ba0aea983d12704114c162e780eb04cd1ab635186aca60712dc936c2cb24d94c0622a84a0a5ff03f423a52fd8b96177297dc11702b5421673883a3210a0edc86f52f9818e030c0c052f788361352940ca0114924a044a952f5a1b63a441cf90a4a5e7104c2364e8d9d1a4282978c11b030130de635893d07be30da977c09b079d4b1e07592c6a5db1aac35c52eb85be4a3a46bc27b11ad4ba62cf85c48ab7044c25491c48ab3156427b855aa5cf046c94a4729a566026c1048729035a06bc19c83d0a5cb03ac2e7817325c71a9413252e1812e06dc10452df81ba039401152dd882611c296cd2d9024208ea96dc03b034d4b660b2849ca5af038c0af52d58bd6180295fd2bf02694b4e115918aa5a302846db52cf817a08ea966c0fd08e54b2e918820889370c14181849aa593026c10452c78b9e0992962c10b021203948a452c3893e05f41e6429185224aea960d26b026d4afe33686aea4db04442f6926d026d49d62be9274a57b06ac10252bb835608240bf8274a573104c8b052b785b24a0a95ac1eb2567026c10352b180fe4abe32d86cea55b18e436352ab822e036c0af52a9a0c63b2c2299030a54f04742608160a54b452408552a389f214142e2529983e24a62950c1370cda1afa94fd1d70a3a171294ece43014236aa94dc18b02b54a6611a8022a52f146c2ab529583d60aea157c111055d4a4e08b811900454a460798472855f0b2c157528f82360aea946c11701be057a945c1db24b54a262c083bea50f44e41e85285805e020a941c1eb057605f4937528182220abe2f682aea4ff1d2c35c527d81c2036c011520da41a057293dc15702111cb6378872ca4f3038c08452778826477a93ac375077d49ce13c8108a4e303d413a51b981220f0257ac4a1093e104c26c410382f205fc0814ac5958a11d2464c8c915e92be62be91b8919318ac57c862f119149be0f58206958b059415e48c9958a087c464526d8c0249ae3378774a4d30454247526782f205fc0825265864e1422931c52b037d489e08e849ea43b15f41df520f8a5a0ce28f5c5eb091d476e0c580e302b94746093849ea37f03c415051bb81e2041a8dcc08f077d46de38186caa363038c08251ab806e466e28d819ea31f0c94239471d8bd61c728c4c0c90b4209028bfc00f0032039a8bbc74b0c0545be2ff85130c0144960199124a2330c0c9074733832e1cca73ec2f922dd1df60cc91be8ef70be48d847799dfa48723bbc02923751dc628991768edf144c8bf476ba31e39f23b4c4db244d0e8e1d283a28ec70edc8ed475b805647aa086c21d02191d5e17c91d08ea30be48d5472b8ac646e2394c303236d1c7626d919a870300c48c441e9832e07a20f3c19703cd0df617e838086370bec18d432185f60c82133c2eb04cd069e0ca81a6834b06540d241a3832a068a0d4c19503510ba617e837c84c70bac13142ab85d20aaa0f2c19703c908ce0cc82328463066411842f185ce0bc2188c2f906211b0e0189118861b0be4186431585f20c52206c2ff08190c7617d831c863f0bec18f432385f60c8a204c2ff0811104617f841088170bfc205448f89b6123a1dfc4df077d19c636186708d831b0c36046b18d861ac20b9c72b02e519b6395866c8de31cac37846b58e561c72006c6b500191a4635a86908cb71ad432d464f8d6a193a31fc7290c7d1c9e39487268e231ca438846598e5219623a7c7510e9d1bbe3a886ee8d371d8c34d474b8ee21dba38bc7710e2d1ba63b886e88d571dc435546438eee190a38ac7770e291c1e3bb87068d531ddc354469f8eee1a7a398c74b0ead1c963a587248e1f1d2c38746a78e961a9a391c75b0e451bde3ad86f68dc31d6c370468f8eb61a3a32ac75b0ca91c363b5870c8deb1dac37a468d8ed61a32339c7690ce518ce3b486328dfb1da437e461b8efa186a397c7790c351cb63bd861a89eb1cc427a46758e5e13d2339c72d09e905ce33981728ce319d40b946438ce205ca006c643001918fe31f800c8c7718ec00646378c6e0032319c63300190aa617482a8855b0ba415642af85d20aba246c4db091911a626e84688783137c1e0437b85fa0dea1bfc2fd06fd0de617e8378881f0bfc207511b8892446a903c305240d469e29691a6a3ab158c8ea51a1860646828d1c303234546ce2d091b2a32b0c0c8ca516385f2458a8c5c2e9231546661819198a30f0bec8c35261898e451a1c9c3030725)) (q (ReplayFast.packedGroup 6 0x52be5f68bd30b562b4aa56cc1f0b562b72a55c5eb022652a62ff926b0269529e2d688c8a94b16a42d389e0a947147485954a1898e489aa4fc0fd04ed11a60758468a93b4fec028549b9a9239fc1ae8e54a8eb1b649e4463780a2191c31b475f8e961d7a8f4d1e928e952661fb9418a26f45dc35c4e2fa26e38ec715839d1c5d525e2fc85f52045525685c83452119524e10093c9229e1caaa48c5270645523e1ce8756a91b1cd48a693c8a91703f413a53c98a4e4f227bdcf731ef60d146c050bb869e42eaa44d0e31d320e7c8575471818a51c2a43c18705a20bc2a42c11325824b52a41c1671bde37441a08dc682cf059c83d834f2149059e1a2835b218d04ee1ad9036827304e40b3813a8cd716a4335866d0ec21dcc8fa86030c1e16242ed548188ae4ccaa3fd2332352080a8a1c0010621402e466827f116d3ca68a1900d0b12402a6b5cf291b42072c6b54f2983aa0724794547d824e0af2a3dc049037d51e68d780569c47024c711467783aa148c9f686770a6d51de17893970bbd4fce2d493f2a8eb37b48988dc0a8e7374c6fd83431b9151c61588240a8df104c22e546d8b12424aa35c22b287151a67708f0b1e21519e2d485dca8cb456c0c05463a46a0702a30c64d0d0d517e1ce8750a8bb453c0d246d98cfe1b648c351e7a3ce4daa711c0650405381e74d8e07049e388aa2ac3591be11d96a2a8764a8b7132c1fe545983aa4782042c1ab2795020604280030101515e0158051235e1d427aecf5d039237eaa2ac74f0b1d514e7ad81c91bf151462d48c1aa89f16a41448fea9c8339041ce8e3ca89b0e7c72650e7a166439c1cf8e9ca897030411f5219849e4862a21c599016608c2956d2ad0621503e059940ea73300ec36286cf0d8e4534327863927314b9626e92e48473141c11c4e7d8a2a39f29fac51327e945ae12b916aa79f0e749e753678a1a4d9a3bec24f0ef950762239442a7c700bc9f1540d8a225032983c097260d03e607c941ca79703c49e5530b85964c2a973c2dd25cd4a9e0c792a6a893064c8cf476385f21d8a3adc2f90eb51cae0cb872aa64f1164993544780b615840f3544586b6112418954438a2e0d6c189544189220e42a1fc03702ae039aa1ec50701f6008c1968472a87702e4073542f898a50baa1cc5cd04c950de28d81e0a86b0b6ca19c1eb27a150c60328061040d50be2099146a85b0074009814f011550ae0c784e4a363062c8d854298a0613f42a85427808e0cd2a12d42506ae0d2c83a54259b9a0cfc6e0542382f605dc0ae531b803203dc98d43dd808606021eac3d5121a0f745fa5421a84224ec1f0890ca8430f9c1f18c14a83b06c413a541ba83602a40528d4aa83737740508e7a9e1711342298f0aa8335084a0c941d06a2506aa0cd421283236f41a48dc4a843508ca0e94212835508ea0c8db8a84350741b19072a837506c848541d86ae5072a0fc523034950761ae83452175506e1b1834b20f15066a0c8ddf0686372aa0cc355067e373a824d41907660e748245419a0660e84815541789ba316aa0ac2c1058625b2a09c56500e2131c1c843c1811e0f7c2be83c0a82301bc24a8390a81f1664117540d8686494aa05c59f0b8150260fb8206a80f14740ec819ea80b00041895403817a039a330c6470cc150068a68644a7ff065c100872aa7fb054c88e53fb8c9e1b6a9fcc26904794d860cb850d26c14fde11f82bca7eb17cc2d753f38b56313a9d1c20127454fc600e80e6a68b15849a253ef862a4abc04153ed8a4600ec0e781a4a7d74abc18853e98c16171a9f3c59f27cb02f4120431f807e149c18f463b8e0618ea9f1c39f06294f862828428a7234e44367439380e215941c953df8b3e09029eec27504794f6e24093d98e1a1b1a9ebc6550c914f5610081a4a7a702fc211539f8b3202cc18986c50d9e1b2c3498667273d46ce18291b2a73314dc9cc8050a7a3049c15d53cf8abe4e2e28a938aa41f012490753cd87e20f3a9e5c29504e94ab69568536a6cf07549b353c9807e06929e3c5e70aad4f1629593b2a78714a419b4657a2be195a9e0c0d7081e1bf432f53bfa6b210229dec4ff037d4eee2b28390a77301741d2807ea76f134408e84d885d301742af82e8a76b14841a8803d063d4ece13481c08a7314841a8853885d30e9417453b184d208fa9d7c56f179d4eb6079846ea7570edc18853a980de01c415d53a7802e0e3a372c05d0abe0e9437282e8a74b07c409182b4a7470694111868f0cf54e862489206a73f1cc41188381059616ca9cec2f1272e17729cdc00b04614e6610b81a4a72f1b043b353958d261aca9c9c49107194e4633380d48ccb02cc0188664a71f0d9c2a8538d80260074045538b862a45b42ba516b887e165c8b54221840208829c4c03b00a54e1e2b0876ea70b01448fe8536a707148429b47478e8e19649b55381842e15d29bfd1af06254df6050804ca6f700ac18991af00a14de601b80e6a6ef02dc3195375843e085c53653738256136290cc45324314dc628285c0a6df167405f845923fd4db601e8052a6d7016c03f5365a6ca0c429b4c56500e207d29b3c5890a6d4d9636793638c9e014a9b0c5610ce54d7e10f821714d14d760ec91b4a6b7239c4528215121d472e8e587768b63143c12785b0a6b31c0c36b45b18b3216c29abc64500a54d561ea8bc507b2) (ReplayFast.packedGroup 6 0x44a2589d57717c90a0680a8281050a0a3457e4a3994722872140cb1305022dba729ce6b07330e641d483b1072e394aac9d5932b2a0ea41d88e2aab2b38c41db8ff0ab2740347fd83ab1c751d0637a8740ab2311ac2145577aaee2f3242cc84f10b210144224399ab220e641d59088ab23397c1ca8e74ab1f1de477e8449085e3c12ac6c17b0939562e39186c8ab1312b4621558780de125c0945585887e395aac1d101087a3c42ac0c6f50e8215daabfc281051a2ca2a30cb9508f62e92866d01903aa367a80aca0514420a0c4f64ffd86ba0d148664ff38866111487e4ebfa8c2014275ecebd1d8210ec75f4dd59baa0e541d48dda9bd337a4229843d202937a67fe843f1fe5357e6f48d591abe10ec6b34de9aafe114c21e8de8aaff372421f8dbeaafb0ea4a27552d898654b2abdc5970b6555e621d93ceaaef11e45eb4a39948611ec51c55759dc20d5c6b15573aae636cc6d283551b5555ceab9836306ba40b2ab9d03506ae414aab8c42f088e37a2a3cc751005651e2881d103214a42cc218909ca20755c42178447220555c6887843b21f13d2601e803b1e91550e2d09542aadf2fa41418b10aadb4be42114eff9dfe10ec76f556b8b9a098a7b7cf6d1afe0d5c7b7556986020dbaaa9c30106d554f60648460a18b07ac08d82db05752d8696e84d493870484862497f93860b14168897e9387270c1618b60a26f0b3c89b94d6a87305ec0bf80732291258646a896105a654f289dc193052a44ea842d43902d60ab246ad553043e2352738c0cd02110e8e738908507460ee41da9088aacf0b245985137896e44daa33d39728cd47968f28e3101423672ab2c07b07b2390aab1c8f705a622daab0c03f034d55661098a94aa6b0b3ca9a500baab221c416588d8913b402c44e555f858e0b244c8486f859a0b0443752278982489a7eecfd91fd20e747ee555d9582084c529555b85a649aa82fd49520bd2de65bc8b80aab30b14168886eaaaf0f6461a5555843e085c1f28a68aaa300d404552fd8b5206241449323272e4bf29bad3752aa22e32aa9c8d504262a62aa8c2131511553e25b890caa9b23ac4938215114d2c26563827f16112cd62f58b34aa6354c447b553585922ce2805d00b043e54d2aa5c21510d5552619292ccaa8f17044e0554581e248daaa1c0c9084d42fe84a90bf068a378aaa0c27f160554fe1448283149954ee13d8a5ea01754ec58248d791ae402c47a48d791ae0a2414188b291af235c464553d931a524610b895a91ab2eac10b8a78919b00fca48489d919a227446a553b842e2962a9cc5a90b5624aa43fc87f059e0b44436487f90fe0b3446555378f92084c40155358426297244ec215113954cea99889aa6874d0c10f8217149d54ce4638215116d2a16542821316f954c645882151285549e1a290c894ff549c53f552f94d215bc53c520191ca480448148a9aa6254bc4545531aa62085c1098b96aa6329bc10f8a8caa5f23b410a8930aa5724f45498213174954a6a94952b1746084c548552b843e54baa94d52b1275480610a88a2a24754a48918ba904262a5a891d123240154a6a948940aa5f085c539552d88521182a95c8ab042a23c2a94d12311e9549e10f821714cd549605f845caa470ca40254e1383b2384c0508d83040235d2709ce130402386aa90ca7d042624028c1c00f230529fe53f821316d9547e2ce91ccaa3b0d0c9c1551b84564afaa8ccfff20320d0c7fa5517858e2cbaa8ac1f100e5544e4c58b3705962e9aa88ce47208e0e7c818550f8ade4452a83d0550b12414a874c39f1dc5431686284a092fb25f45618b39058e2632862c49f0836136285cc52126cd37764be95068693377485c83630692373285ccded069643126eecddd21720d4487450c38ade2dfa6f5d0a11bd60d14861550d82ce37baa4ad49506b20d946d25495a06a0d6c6d9505fa0be40c41ae8daea84b5094a4a8ddcaa173774846835d21d1542600b800f036203d40255507975626341658b38847303e411c498185820b341678980aa0b50545af897b05a62abaa81d2df02095406a7f886097330a245894b8997122e6423d847916c953fe426847b103953f60fe82b903e953ee36d864f00a953e625b84af181d513e28a945693830b3ca27497d92fa25bc1618ab092fb0b34160897c92c3270410a82cd059e25824e0c2cd059e2702a7bc2bd05c953d6401879d059a1f5aa79c59f239953c60318061030153be0078011013953b606282b1047553ae0218336a9d308ac9634b9996de11dc5c74b8997322d9c23e8b88a9cf090413b54e5860a1172a71c35d1a9553868ee85c0a9bf175488454dd8d5a0aa2935c5eb095e044c93546998d32096aa6dd4c3109d2de62578b78a9b3170c88754d7830e0b3417854d5830e0b4417893972995534e2a6939587ea164a935c13524d647d216bd39505ad53462a68592882b105423854a9896a52a2a67c1c303c11d962d4856f0eca176aa66d18922c14afe98582cb02224afaa65c5a70bb95136826944d206d5326781842f1dc53b7676e8ee9068a3582a63d01b1fea0edc71a54c5835a012aa61c305060211b22f7c3050b42142208ac5ef022a1232982c1a1260953062ce85c4a97f10548ef54bd8c16170aa5dc41522c152e62d385fea96f02740c054b581e646c2a59c5ab0b5228daa58c3b91cb1))) (q (q (ReplayFast.packedGroup 6 0x87c4964b838c56314c60283e512592466af983d32be20dac26f832509b618bc5c1862b1862087c48c55fb864e0f3aaf9c90b2be124e61f495f2921718ac26d893912162ed41f288fe9217136c1f083e7121524e626d8bdf18220f8c49c55efabde2f72afcc44719dd57c626d95f117ba136caf755f187a6137c26d8c2f09ba463c62855ef926e0f8c60755eb82fe11d2af0c92f07ca301aaefc1270941575649183e51881574e28b95e097f313746038bd707c624ba5fbc9350b4e24ca37ccbdd0deb303c1f08c628de715bc678458797f2169c5fb43e98e82575437a83e909ba33a4673835f0ba610c4aef847e87d31d04aea85872bd60d7c26f95d307d21be438786f2aba757542c395eb06be574c3a085d30dea143c1bd83ad0762338c6758c8f269a1414af7870f0e7214f40e295ed806a067aaf5c7412baa33a437ac50f06aa0ea4af595f10dea1b1c3a88c7e8007137c26d8002abcb110c67555dfab8e5772aead5d50e82143c67895df07565792aefd5d519e21d04aef843b2bba1bfc38686f31a59577e28795df1a1e0e54af2d5f11a59577e28795ed06ea34942878d332bbe124428295e7196600c4af28d2c8ac700bcae286dd06210df626f84db00be158c1be55f789be136c26e8c51064a30baafac00b00f957ce6958361190556fe1bc95bf09713326aa18cc8abab0d7c1b18c7eaba7137c1cb837907d21bd436f55818c6a4d3c67c46f38ba6137424243eb898250aa1bdc74106f656041f58cf10762323c27c839719c64d3467380672ba61bf43aa95d52aa10faeac0837b0e82573c26f8cf107d657cc379858b07d157ce27c86d10dfa0de4671934d2ba6339a1f5c37b191e146c1bd8cf10e82573c26f80a507d61bcc368837919c61be4387958109f633bc67495ef89ba174c23f842b089610c465193a119cd56061bd87412b9e33c467583ad0be6137c2c5958107d1576e1d68cf086f71d04ae7850b2bb60decaf795ed874e1134af895ed061957be2858d33075257c469455ed8d8e1bd469695eb89be0ea42c383e8abcb137422385d32bde0c4a1bdd5db0e82573c28584df06f60eac01795f12bda0c421bdc7412b9e142caf2843b2bc2577401587030d960c341d48c8480071b5431a86e10d8a0dec0018310abcb1d04ae795db2bd6128c27c95e507520e54aef55e58a16137caf895e52bda458aaf8c4dd088e174c18695efa7b211faaf2c50b09be579418695ed8d8e1bd4af655e589be5794af6c3e90b0e34b2af2c4fb09f2142c26f84db0de61bd436886c70622000c1bd95e4abd7142c26f8c9f0752161c1f486f50d8e0c342238c98abcb5794af555c589be136cae255db8e82146caed55eb994e4d3465555e9888e113469455dbab9e142c64195e91a620e9c22680a92bb557a628595cf0056578469184fb09ba57a4af38cb108a60c4c365870f090234aaaf4c4911a160e543a886c50da20de469b55e788ae481aaf2c42b088e11346948d1f2742341aaf1c457274112e626d84b8abc310ec18991b72bb9577e6998c9f1a1e4d3469255dd89b613742cb8408abb7137c1f586f7061957661aa83531a55575e677835f19d157560aa8159194645ac66b55d38b2e136c26e84092ba310c467455cfab9e33a41b08c74ab9f0d5c1a98c7eab9b136c26e843b0b2e57343ab44b98be612e2ae6d1b70811572e240803d0e1618d418e55c989ba10cc24095c12b8f1bf4385437989be136c2af8378a69f137c26e934eab8b01741bd55c3806210f418791b72b83136c26e80b5081556fe3688720ab7b05dc237533d807a0c723a0c74119e53316019933c8e835704ade8ca12b7e137c0fc8cc51a7615842c585150aea1d041f455c186a634baadecc87005e0eac26f95bd01460fac37a86c7238634eaadfc3a91a7556f61b08d2eab7717641b2853cab73009c02855b783be0422adac5f50a2615caad9c3df15c14d569aa8bb6a77701c49dd55ad809256b2ad8c19309c956be89381c2ab5b14b419b55ab860a105c91854af917e54e44944d8fa95e529c56585a917a136366c78d8d0682362aad4d5a91092219c2d587e4ab53529c42385a90fb95196a328208ab4f081c04b81c0a94f169ca5355a5a2a2568c1c74c0198062b5c2d48c00ab47024c10355a18c9a0132acfc52b03812c1e2f682af160e17fa37bc6f70d9156762f294bcaa0714742e352ed909a540a155d2ed055555365a6821d11b9463e192918f02fe0f3a210d3b922ba0ba202bc38507a1015621084a08003015c0008054a96756744e78895042628429bad3752a9928d6a598a34aa6709fc44e4b47a6422d1aa93d1d902b9480685395271be129fe53f9200a6874d0ca99559dab3a087c10a8880ab3b271c10b88889497483c1044a35919228d42d68a4a9427284c44b821f148d440614a913ca1cb0b241678b32968f2dc41608b4689174394889848b2201566e253840521f91d7e3af85fc8a6714cc2ef5583ab0642c2accc477108d565e267860cab2b53348b340d981e209da069c0d9000a034a3a9c03d0b1214340ea852106a24e12247c3770afa15bc25585eb0b1e1d4c35a86f1091e55de0b683beaa27251c4a98215129d541605a80b31f5551ee4a78a15059627d2a22d5052a2546e60149444a2d7144c8b545818b0246e2a0ec02b28394c66296947aa02b03dc98c4e6b85be) (ReplayFast.packedGroup 6 0x4ac43a8470988ce4cc237cd0c90876430237ac0b5087e165c20746c18d823aec21d8eb28d83114c21e8fca8d3351740f345bb84fe08ac2f685a90b761a6230bc2e102bd178e0c981048b771a7c35490848b6b04740c784c102bd161e253876886f71c5c384432f8b7616d4284432792320c9c2f1851907a6573c1bd84df065e0dcc5d7432f89f20dec19791990b0d178e1e985e30c420c9c30b859d187a12f4592461787a6178c193819309ca189c30284bd0b7d178e1bd84df09ba30ac079847106f60c9c30b86c10b3a4cd426f837b0bc6185c2a48c3512360f945fa46c189be136c61784dd24ee30aa2c3c587123e33c230bc5e307a60dca092c125285d178e1bd84df07aa2f122eec06b071d161e1d883a9191d0fa6079924287cf04740c5815c870b18d418d4383a58217fa1bdc383070a0f9c1e9918f06f60fa42ee8bb70b0e12448ef45dd87060e141bd83d307ce463c1978bb687070f9c1e9918f06f60e0c20ad42110f10e0e1f383e907060c9c93b86250c3e16fa1f3c4dd06f6302462c861f06f613741f383831812316431285c1064d0f9e1bd832709ba0f4c28c838506e62f5a1bdc3e90c42189c1c1832709ba0f4c1bd83e7082a12f42df8519070a0dcc5d9441587a656c21f3c3e907ce12f42c343e78c42189c5a8437b87ce0c9c1c186210c4e0f4c1f4837b0b7e0e148c7862f0b4a184c0b495b123be128c2608491065e264c5b18bbd05a224221f4c38307a60fa413c84150bc62e0a20ac4db07d213746288279064e477c993810887d3136c26e83d3082a31441f4918f17b90fa61f485dd082a136c0b486f50c3e18b463386c11739177619385a50c2e17741af85da8d831d9c360932315dd10565c183d3231e242a1f4c38307a6105459183e8882b105426d83d318ca18948c786f8964709e420a85e381e6064cad881072bce477a1f4c3e9082b136c26e8c510c4e31521f4c3e9064e136c1e98c65231e17842f18bdd19aa0d7c66843e989b60f4c313862b18d2463c1f48be08707105431786210c4e0e0c193859f0b4a184c26d816909ba0f4c61d8c5717263154ad884a316ae242413c8283245a2c8a5abc4db09ba0afc16882c5136e44a45ab49098bfe49fc17844158706136c1e983270b3a13746288c0b18250e0e193859d09ba0e0c986849d228e05d40bd841516b22fe42388909187e26e42598d21085e33aa5fccb59064e16741c1849d02f613742388c0696b30f4c193859d07062c9624e817509c910561e984e5064e16dc2cf84dd082a317460389b915d62d6425b82d31996337411582e5164a0bcc1394383864e128c3028383097a13142da94bf0c2605bc0b484dd18ba301c4dc8aeb18b60b4c8fa87730cda2fe409b4383864e181461d8c5f070618942e1438389ba316462e8c3f0b3a301c9db856f0706128262fc3270c0a30f631385c298770c9c2ce91de982757ac1e74385870a0c9a605c3252bdd0e1628c838498131374af04bf987620eac6784bf7850653525a8c5c3064d24e609382b89267349421e8cf0923f0eac64f4915a72e176a484cd29074e33a243ccbb712020f945f147418e7e45ca2c3c58719d60ea46994587874e576a1f4c3e118250e16aec95d6870733c4696842f088234942488d32865f0fa4687839519e10c9e1e98919070a0c9c1bd832f0c56137c1c18c2517de0f9448a438389be1d041c286270c420cbc2c3862b070630f42d38c3a87070cbc1c286210c4e1d0426f83e507050fa61cb83a919c50f9e13c9448870724842d3891e86f712f496e817709c90cbe1e98327231e0e1448c832f097a51ba197c3d306f60c9c19783850c56189c2a88382865f0cbcafe438386f60e1431589190c420f4c3a083e9064e189c1c189391a6e2f4c9d78bb087074afc1e58325065e1544af94327870a137419386270c56317c60583e512650c9e3a083270b4e0e1426e862b0c422d446064327870a137c26e83270c5630b448b83e517e10c9e1c2891906f613741e98bf7097a1884a72942b09ca4b0c315817502f20e0c8c983cf10f22424604850907ce0c9c5d9487989ba21e41f183e524ca2f6243cc4dd126a24c443c856f096e34ca5fbc38509ba2fec31595d496a317442d38bf707ca31821c2c4dd16a22fe4a8d8325070a1d0457585ab0b5a505c30e8c5c870b2d445fc891909ba0f4c976951b06020c941948c3f08c257c41e6838525bd546e1e9836b17f14bb65fc83d306d60c145a88bf912320dec26e83d3064a0ca41938c3f083214241c183cd02f205fc04a92eca85f048401152bfa57e111c221843119d6124467352bf99d210ec2268d1f092234a25a8c4df0e820dec48c8bf907a60dcc1b5852916a2308c95f84df17ea246c30f83e518694afe61c85ad15c12d4626f84dd185605a495c841308ba1184a178b1d0946130c06689ab1872546caef8b51257e08ac570551b89be130c61c84dd185650bc4d580cd09464ae458e841302d2454424a95f9071e1414aff801315c208fc15e951b16a157fe26f883509ba30ac07d8470abf3137c41a84dd18560e24a5f8508abe757e46954bf992321d04af98bf90826573c5e689012bfe2f8c1f28bb6abff187c3128be70b4e2f92afec3cf02fe11caaf2d5e519d157ce8ef8bf8abe305f41e484a09707137426d8b829233137448c84db2be218ac629862f1726)) (q (ReplayFast.packedGroup 6 0xc7436b870302520edc1d88fa90072362c7d683671f4a0e947d383b91f5e01dc2b2807128823eac0068eaf24b63ed2006c433001901de1db80771ec104a62cb8431081101de1db803907623ea41b38fa51b1600f4013833d0142013c1db8039067a0ec47d48d8b06ce3e9401e89351e3e14ac050805b032e0bec013889107723ebc1d28fa70c8a192434086330caa01dca2391ed015a01f40ff82a3025606fc02280410302125409449358142009c75f489180720cf41db83b11f520ee47d783a51f4e49fc1b38d8b1f4a009c050803d256222447b089351e3e3afe0e48ebf18ad24d693f92b1126a00448cd4935a4fe4ac48d583b7074a3e9c1dc8faf07623ea401c927f1b16028495888911ec2016c0cb83671f4a0bec01e802709c60cf4757804f0c8a192434086330caa511c056950500fa07fc24890c9288204ac8fc84d509a61414966952c91230d9c7d28fad02ee1594038915128820fc47d5846f08ce24c4448856f043624d431188eca5630edc01c83b11f5249fc1b38fa51b1600f405080271f5a0cf41dc8faf074a3e9c0e280510c8a1a0431a81db24ef3c7c62b927700e23d8293fc3b707623ea40bc8039074a3e9c7d8927f1e3e4ac41f89151040e4b0c1b7923326a64b048b352c3a6320dba960c207052a4d4a958c3b707723ebc1d88fa909c600e41d28fa706de0f0c1fe527f876e26c293bd187063e119c1de93931f5507360e68052a1931154864468d8786509a111c6830d1a088a491c4f31f4900e61db89231e3e00e44d8c3b11f520e947d38d8b007613cc4d88fa526a23d824d8c1cb18ae08043418679283d248e01c83a5076e3e9c1d88fa9234a3e942798d8a90f30e4493293bc89e7009c43c4077874a0edc7d3801700e206fc7b081ff288d00e61db83a51f4e0ec47d480391e3e0ee47d78fb100ee13cc29581db1246005c0388207037d248e4d883b71f6200e478f83a51f4e076c29581bf124649928d2c3c32b5926c61db80391e3e3ec40ed91a5076e00e478f80491f4a0e947d383b91f5e3ec403b852b1d5e06f4932849113623eaa932d3bb25660e328d2c3b700723c7c0248045074a3e9c1dc8faf07623ea47d8807709e614ac181950912460e4427c93c704e5248e1db83a51f4e0ee47d783b11f523ec403b8eaf09223eac49183c31f4a26c67d68433001a362a491c59107f513ce757817f00820f1487a93c309223e947d583f9097a13047d6846f08ce10cc4d8807b124500e61db80771d5e00b41d88fa907723ebc1d28fa7032a00e403583c521ea0e3c8a8849109fe3d84a828fab29d6016c17f8fa5007e13ca01cc3b7034200e47b083a51f4e0ee47d78565282208249b481f7057100e61db83b11f523ec42c883b700723e947d88c5704021a0c33c93c9038a071c2ac85e71f1d00e60ca83b700ee3abc0168fb107623ea41dc8faf074a3e9c9a883c327863d8401c801700b60e3424895051f560bfc279c63f0d0e315a03bc3b71f6213cc03b50f580d60f141c6407780ee0edc1d88fa9077213847d743f7a7f64db203bc3b71e3e0ec47d483b91f5e0e947d390f5091212447d580770bc23ed42cb8fad08620fe41de83c31f4a149c01f8467277e0c8a03bc3b707723ebc1d28fa71e3e43d4248807707623ea42c883f707863e947d6846d16260d3c6c650f5832a01dc1db83b11f520ee47d783a51f4e4eec2688f610ac243d42c8860507ee3ed41de83c30a263e94293803f234a3eac9d091d38a0213ec2a851a59f4a0bec2cb8fad0cea119c3698322a1eb0ee41db8faf00ee187426844f3876e3ec40ed852b076e0ec47d4851b0b22155203bc3b700ee362a190c489277501de1db83b91f5e115c7d5845b1f6a165c21583b11f520e947d380771f4a4d441e185291ec24f0cad68333002e3c7c232838d09121024382868918ad01de1dc83b71f5e115c28d8fab1f5a119c01e834f236a07140ed8f1f014253ec8c3400d816a0bfc016803d069e119c87a84f309de0c8436d86670c9e00340688077009d43d605a802d007a119c20690f50e0944a61e18336a1f30bfc01e8467001a1c1420650f58cce193c068807b009d43262ce8491084d42160bf817901ca0412299c5cb08f614ca7e5c29b26213af616985a90c053ace08882cb026d37a6257948499bb52548f448f791ee226410f8a1499ab44142c4910691ef086c10e88f699970e6c1d090a492eb474c2e0496392c62604aaf897498d30b2c5534c6584024fb2630c491264d317e328868118af0804a234c558c16540a61ec031272130ee2828426986b140427d8556982704441544c0b88c651042304c098b2e02d49a44c0189d64f025fcc4f70a02171a5e2c2c90b752ebe6f48ebc905720ac74e8e6107523a0a1d7cc01294e52b21d6c3af075a397a415c82b07560edc87a482ba1660ec484a47b98f720eac1db90f08f7342bc1d89090891713f428387b9105a208c415882f104e14d42d385bf09150e9e1d483a6972714542888517222d2e0e21784471d152d668d283b1075239625abc4ff09f2154a37cc6f920e92d4628184fd0aa52c968b0914496474b3498c948a810700b409680828a6f148c29b43a78ed60eac1d38e9695df247c78390a5087a43e248fd4c9089210cc84e4919a55e0c3a330c19700b618ca06ac0d50cc2014a485c65701a921e605087528ecf) (ReplayFast.packedGroup 6 0x186e29395608b773c2421e90fa891703a440187c687e70c0418183f3079508b6402886281d31e1c074822d091616ec31787e08b7715fc31792b705c2188c31485bb1f961f0a2ddc861178a3f2c3db457f838a202a245c62f0f5508b60748787045a2d7431782930fd508b628380210f324adc12082ae81d31e1c245880d256e201c3d980e9011e20ec3fb8629045a1f6c5e2883881d34adc40384a301d208b60c284a30a0e00843148241045a0abc3f787f10fa61f9c2d485ed05960e0c03d87e8855f0a4c916422d86060c1415740e98f6608b495b8303060a03a4157c10f0226044425087fc845b0c0418284dd09be4eb441940e9a56e06143388629045a03a407582af106a18a431782cb10c216ec3f042af86020c1423787fa845b141c27e85c105d6190c0b986690d4a1abc11688010faa0b4c8e281350ff2033490b422d845a1f94433827f28d508b63ba82eb0f6607fc17b85ed05963acc157930b045608b43ed88c90b9a4c548b7861b0afe1cca338c2eb256e061433880e901d620d431488110fbe1fec5e28850906b530c429481186020c14237480d8c461e1a245c7870916201e317879089171e1c40386230c52122c28384fd060a170422e448b85c23f2c31486230f1a18bc316849b0f660c0c1828b5109160ff4406885d21de423c1ce90ce900f1e1c00f80150116201a407c303060a1262406c3d91069202e27e8809802a067a403c303074618bc41448058f5612bc42b48038c5620323c3c80d0c561e1a3f9c07b1d651e6e06785ad29511e1e3d9880d100a1e1c403880f1006525431088050f0e201c40783df060620442b790bd0f36522c404880b06ee42223cdc8050f0e007c00a8303060a1e6c04584b700f649b473a87f306ee5172404c80f0ade1e1c40383df011e0c0ca45880b0bd60ddc255921d21be1bb4a2d874b21b6202422385faa17b201400f80150606394c868909301160ddc1cd946f1015200e4028787100e203c1ef84fd0a060c041fd88030c4220442b790bd21260d0c313855121e1525618081850f360dbc310852f1022123c405948b8982126aa42c54f2ad151be26090eea62b0b2c98a546d8b725392a2ed5df10151ece1808303284d1e0e3d98219041a1e0a3d9c78104261eca87bd0f7214210ec884542f860a11dc8ef884c8937047424d485d8962129442e542ba152370c1a890768f1b210c3c6862f1012087c3158844a84f026c1e8541f8c4e210aa0bc29923754bc60c592f095670b444b1498192c6260455953c1921a08645bd53bf896a2682155c5ed05554e469c88a2496c30e7c82549cb96c2136237bc6f707d922964528a69041e239a4e4ca0504262722446c9cb11194ef64e68213141d490616d9240a7434e8452053af824654524a5c94d12ae2f144a553a19126085c4e649cb940e084c4e5539ba9e252da9c9c9d91106084c4e253918b063c7c10f888ca5534e4456192a9118d4e469c888b7043a27629c8c21b043e220a9b8c94304322eaa475c21b11d52e8e10c8ba2a5834b249605357843608644874f1f91ce3c7c503534989f24dc297bc87d0426257a976c0c922c14b0e0bc8206a583454410252b18c3a171a635c59d084d0e1e04a838696bb0b848f9458d96ba1634a364b5da122162c8574b2795e631ac5938c6d178a2d72954c21913cd284e50992a9043a086c47a52a9928208645d45277924e49dc519527fa55249fc76184471da549fe224844b207149de10c8b8ca49f087410f8a08a3f3024c8f6c06f03012cf61698b3c93a344aca83489793a2085c44b51e785ca07f28aad1551e0e111c78951558892114c8874a85950a243a742cb831d0a10ec7494faf84021584a0f800703cd39fe9ff8f729c2b38541008e1c8f731ee474c87b91cfe1ee41d48e5c9f57479c62b4fa7892213527c7c4d909aa3da624884609ec34bdc26c4ebf938613526c5c02f014a4daa086c10d1d7e362a78fc21d16f9229610c820d11493afe107820d11e5362e456821914e92c9680483a92035107e79382011ed10cae180832b01ee11c420f8508953700bc2888523255926c6152939b03d10e1e1c383cc926b00bc02d807f0ca2196c34086cf03ce13a41884923a632451495991672465123e1eb848e850b0a1454d48918ade2ada2bdc0f10af5034e92780d28d5b06448dd407783de081201cc2c904564b4c35692c6801b22441db8fad001a0edc01c8f8f03be076403b8fb080730edc01c833d001a362c49186450d021cf436d81c5126a3ec428685892b7524d60068039067a0edc1d88fa907723ebc1d28fa706ce076c93b8fa4924707142b24891876e00340e2864f1b1600e419e8565814200020e6c03b039900361db800d1b1501de4d88f1e801b00344488039076e0ec47d483b91f5e0e947d380771f56124487a92f906de0f0c1c6838b00de1414ac8818080ef0edc0068fb112460edc03b8fb505fe100c013800d1f6200e419e83b11f520e947d3935107863d84094819700b63c7c0e7803b26ae18cca82925b1d5d01de17f8403076e00347d8850d00720cf41d88fa9074a3e9c2cb80771f4a4d441e18fad1ec2174c0948f1f0a46073c9b0915482532c949194077876e00342798fb0801b00e419e83b707623ea41dc8faf074a3e9c1b38d8b1f5a3e9401e80770aca01c48a893bb28820ef42448fab08ce)))) (q (q (q (ReplayFast.packedGroup 6 0x4274233907a8f2720c426587a08f17171cac7478786020c0c1828e6308ce39b2074c62b109e03a43c743cb87de0f2a3c0c853057e128c26584bd0f4a209442585eb02261e3c0c2807b070616a43ef477f873e413a3bad5df09a91cb642788250ade440a10ac86110c61f8416782148e3b15241b743998c420e6438e884908f2189c433471d87320c0c3ba847908f61e8c40b948b0c5620fc4118e530e3a0fbc396477587321dd4416879f0c52122c411877f29160a3c3ec82cf20b51dfe2d687d88eeb0e6428384fd0c4e211c2df87750f02529c3c3472d860a0ddc4188837080a15bc744839f21391c7618183050df215bc42c8e6d076e420237cc30106060c1437c43998996132425e83990f4d1be686a8467216d0e663d885eb0f3e1abc26e83030df21ebc23d85cb0f3a18ac3d6856f1ca60e641f7877f0f42023c2be8377243a343439646f98c52122c16787968d5f1abc37c839f0e391e262e0921681d3085c10f80e90f990fce03d83f310660c04ab28e3f1c7a0fd41a088188f0f0c0c18290d7073e427a3c0c301085e10c4233907c8eeb0c143a0cb831cae10c47304733a102119c838471d86020c14817846720511be618083051c7e119c72246af86020c0c182903b08ce4112353c3770e391a560c38113026917fe2f585fe8cfb3a1472c4675816e19c615282310d2a4752329c5170a264292323c11b0569140e395839d0d021d02208c4dd09b6104218cc0e308bd0c265928ff485ef2acc4c0410fa5ea043c84183a51cb10a3e28384fd0c4e1702087c39d0631006e087830910260c0c00d9083021e0a3c18091e90a0642942af84fd0aa2160c4058309060a425c83a82f703b63d040ca85270c8e429c2cb851322f1191e00d830123d2202c18481c5021e0a3c28190a509fa15442c181db1e82191c83a85070042194c2f885770e7e453430d825f04c208fc7d64653851e141c27e85c08c8f202c00d8ff503be0c24180810f0c8d0a3e184810f06020a3c323d1e91025190e00f801501150c2e329864700990a3e405801b1b820c0c84181df03b63fd47a0828f206207ec0fb8e59214a3dd401380a118be4ee2184c4fd10120c2c316848b06020c248f4801b0606420ca8683a51cb2332c6f5801f002a022c0ac903105de077c7fa430b86020c248f49425021e50a41fd86290f661f1a184c10f0f12006c6e083032106043c00f8015015202848468e5901160c243d987c92a6e085c316881e861320541fc83772916206a00dc01b021e13f400a819f06160c243218fcb0fae122ca9b94f5059e0b0441092e70fe9190e087801b0f110c261858303208e006c087830920c10c2e27e8015033e0714185801b060607ec0fb86430cea02847378e1b1d22157c1ce85150ce2517a33acdd71a96360c6f7855f073a00bc28a83110ce31b1436486810e864e04395464380360c0c3218dd71a96360c6f7839d005e4dac28a93ea8c870c0c015803d00a2192432a864325ea3a449b58f868c8700ac028864f0d9e1454a27945f06330edc737430b8602006c08790c706020c0c85a8309873a204a00dc50709fa0c04181830523d2006c1a2802b216a430418485832a1a4f3c21586f9087a3ba492d854b0b890c2600d83450602043c8f4942909fa140c2aa81df1ffe0a3c81f81db1e8e54341808303216a00ac0fd81f71cca3df4050839f1f550a3e17782158c52122a00dc643060247a408783031b9a375c00d830b061200bc6a5880b038a077c0ed8d9f1aea186c33e867b0d4e1a143a1828f285219d40fd82151b1a09146d7428f8602160c8ba950c80370c0c6eb83051bca0c048f4810f09fa140c00d81c50aaa160ca868671279e496c9018d6080370c046e691e9060a0a3c0ed801b245e4bfc3d987bd06321eea147c3031bae0c046e686431aea186c33d87430d5e160ca868515051d1abe1808dcd1aea186c33d86850cfa1a9c33f803f032a0c0c6eb83051bca47a408784fd05ee140c2aa942903be367c10a86751b1a02dc122863f1b5e017c0fb8d828ceb0c0c6eb85070042090415191d51b0618a40f587c6842b141c01087d3042a09c43e2824103d64af2338c303060a37946eb95791be10a3e2af839d0ae908563da85d10a960a3c10a87e28c87141c12f8021047e0c048f484fd002a067c00d81df0602190c1a28fb71ffe09847a34643860236346cf82611ae9006e00d85030aff076c0e0456d8016103a2b4c51528bd043e2bf810f0ad203a4245856d042e18bc3e7456d8ad2201c2454569821e190c10f85690d5e15bc3ca4569821e0cf4180836f0ce2190c10a821f0a9e0bdc18183050d5e15a42b6873320ea420c84b83a12142076c0ef8f411fea065429393c905de19e481886750c16165c85347338a0e13f41808303060a0e746eb90d3216a00f49bd842b0876171486e46af821e0cf4180836f0ce2085410f8def218e429401e802b00a219148a693c903b63d5a321c78b043e03a410b87ca8bbf45ec18942a796ba022a087c30106de19c42a6854f0a5e554c3c9885f07de20dc04788650d5e1f440748189021e0a0c89d87ec821f03a417383ef106e137c39985df28ee1d7415f869f2986213c89d87ed01d64b1c3218229054e043c92387fe8e67172ca6d46af83fe18bc3e34671aaa60c041b7867107ea1efa338cb510f8218a4245821f0f01) (ReplayFast.packedGroup 6 0x26c23f3c09501321f023f2c5190bca502a3f1c185096e1fca3f0c3411ccd151e3db810487bb011c1ee45418a8e150428447df8132008a37cc5ed0df11c76262871c8fbb077c8da47db8a3211642ce85e50b891f6622c93368447088ca23440f816a103a3ebcdef214a0d5c87547d58a5614a402580228fa70d6c9bd46d98ade4b5230dc2e302c514f636c861a87ef00ac1fb93308a7714f4273853a8fa300a4029437b86f600823e7c28928ce4c8a00ac01525950cbe00a832e824b005409247cd802a4a4a3e5c01524e11f2600a92a48f8f0054a1c47c5802a4a622e4c0150b9106be00a81ae8f87005493e47c1802a4b7a3dfc01525891ef600a92388f77005489240f5802a03d23dbc015229103ee00a80fa804700540114509802a142200dc4ab00351ed61f7918e803715f42b785eb00361dcc2fd47b3a2a2568c93247b1874a0edc79e477b8a2a1dea3d7c30f077a1bda3d6c02f061d17fe16885fe88d3110c23446a789561a9a17bc2ed05ed1eae16e92828f4f0eac6c543a787a60e9a2b1c39f0ac50f561ea93548d5b025ca62412185261ab202ac12100a91e961938ca88f470c9c67247a1864e31ea3cfc3271a311e761938d168f330c9c64a4797864e346a3cac3271a051e4e1938d128f230c9c68e478f864e34523c6c01524610bae17592e48f1712ccac447898582557a3c1c0992a451e06959947e8ae314542b84779852e09c2399c32719b11cb608e84c523b51c7608e818b25ad024637880908df304443cd46af8bda12ac1bb926886f70dec3b441358b9e04d22ffc4af0bfd190e03391848c7b489451845bb806216ea2dfc031016a16ee31e83128b0f2f2c5a08bd3179200e458645079dfa1de4ac785ba891750941a3c34709160d4c1a08dca89fb4614924449b859e26921a3c48b1b720d1c6de448b869e0d841ad907288d3111c218909888bf110c220842d213d10161658ac687e7061c0c288f0821b0434a5943cba4ee493c475888e860b3c7c9ab93908607145c18940218b9e0082180c3d107fd0a3e0159364845b47cc0454215a1ce39dc84583a51cc104d6010837b0b0d03a6824904d206e0e6c8334021880a11a200fc6fd0eaa55ea00dc6f10d6a0f5c1bb957723d5005600d94c3003e0c14074828f0c4e1eac00a845d08be0f2c2d280cd0fc2218c1698021045a215c09a866d0ee617fa09ac113026a06143c84021803e203a00ac01f051e189c42180e90f56008400a880f10ae12a410a428f851e0c0423c83f30fc20c0c3ee43f3851e0c0423c878d051e0c042e580e9003e141c27e830508ba0c0c2d285c10f565404ab4852f0c46122c0c382cd051224541784301851e03a4010801510c20c0c42380e706010f2e00f946c851f0a3c41e884d06070c1400f845d0a0e13f431386210b810a3e07487a5003e141c27e8303060a10ac426862f0916189c310818710a2126442985bf10960b4425a85a71fe652aa10ac0e7003e0c1488d8edf08664262074c0e9042a189c14787330f010c6614c913c851f189c14784fd002a11dc357881c851f0854a0f40e9842a0a3c07443018a0e13f418284792b1e218431085be851f085400f849b0a0e13f418285c50f1a11e4430885b0c42219cad4959a842b007c182831881d3141c27e8305107a2134310862b10a616fc396401fa9860f2c00f94ff2a0203a42838021103a50bc42187e10c52122c32181590f1e133c3f5823f042a09ec1f9401f879603a418094c3051e217c37c886108f2210c00f80150f12022a37cd4850f7e18a43cb430181d2007c00a808b060205540a2814f0c5a122c8d89569021205fc2a694650f050c061e588430796530c147830108f21c7443043cb8c56007c074801501160f2c31394c3051e03a428384fd060a055426586210b7e1e54ac7881687971e64313878b29860a3c074850709fa007c00a830106060c14045812b02aa132c31085bf2b1e2114424856f0df20ddc1e587928f33189ca61828f01d2007c00a808b0996522c42d8479107d1e5623d95988f1703a428384fd060a190c0aa84cb0c421e2c41146438c8603a2147c28f10991e2628384fd02aa133c3c4478f82aa053ca0b428f81d20c14310864302aa132c147958f107919d62cd8674881b062c905815a87e713f400a819f053e0c041828fd91f1a3f6c7f083f323de119c05b859b2b8e10323c0c83d285e2062399c4fd002a1abea42819e87e70d041ccc35b1b4d03a60748795099613241cc86af298618bc3d28853104a122c168878f07e6087c42746af87321324a6187810c4e21421ccc4bd0992132c25184fd002a0e6415f819f0c5e1ccc245882f104e1e7c3ec81870bd61e8408480cd24d61e621ccc46509920e643ce86af0c5e122c0c384c9105e12f441385eb094613f400a819f0fb21e8431387d9105e141c27e954710591e8613c829f105a16a4484479d88ca0e64399882f05a61f62074c7950f3a03a439988228f3b03a4232879d073203a423c87a10e6620b23d0c12b004213f400a819f01ce1e1a3cec50700420c14a1f8c552b1d03a6a6180e88f2b1e54a61884c8f2f086c24547958e6620a23c3c29f02111cce18083050f2a1e1c39983a50f2e395a3cac301060a1e5437c839f1d12119c73447998c4e20b23cbc4671ca11cce1808303060a1cca3c3c3b7073a1e1a3cac301060a)) (q (ReplayFast.packedGroup 6 0x225a458c9430422087445849439286083c54c49419282084410e88ae92832a5c1078940912f225c52350c1a5c2172285ed513041a257a85bd5130422256a85ad0b108a242a2850c1b90a1110a62318461097a10a2320d3190a5a1e021bfc72b0c820dfa84fc17702b5204e1ad88128a770d6429d47fd86ae1ff284cc0f129cd1fa612687e88df30b2437c45bf887a16fa41bc031106d1b6625586d8a09f00dc827508f812649ba57cc3df15f11ab607786ac8ecf00ac3b3479b85a61e6a604c43f1811140e28a8502a117075cadd4b0785962c1a4ffc18b2a4d22964ff89b2911b22944464b5996b2429474883ab21d541260c59215115121862308463098a10a242cc861041e0864533428190b20a02823d04720920b3c168896ca10703d41395075a8fa0b9282dc6330d8a0c4a827d3e51b0713ec0cf44398872360c84f430d8756114c18692af0f4d412656082d31315411e4df8ba7059a2bda66cc4d909aa124c2304b9999b209ec5cc5045851209fc57f503f869e3fb281ec1f729ed40ee0f882bca05f27fc4df84b1136540161ce9004a02b3c9c0e48d9ea01f03140c04edf9dbe3d4a624cb7f0b522e023fac7f518913fce2cf95029b47007409193f6977b3f9c0ea8d96977700ec29193a2967f36641db8da292f725ec59f8ac1058e2cda59fd415059a2aba4bdc98b282a25ea585cac917762cfc5de8bc5161527fe25984b7189527c64f88a4513ca290c5e289fe9f5708041114f7d84764c6c11e4a93952a296c5498a53178a298a5a1c5a90bb52cf65a18be6880b101455347898f122cf27bac0fb08e1351e7a58d47073a35427a5c3b7073e376a7a3c06d03e9358690d8d61245620c2634c2d318d13d064b38ab505a22b4a79ec2f728f5161e2c38aca9e3f01bc1c645458a8a1422146c287051a23223a3c74722e53bfe82a8e43076e40b277ec3a9076238f26f5d1a11bd51fae3f5949e93d7143c4c044a9981e2ffc25489a092a312dc4a8428593d60a12023c04701e60cea779c0b925f21182775c4ff06753ba603687369303073c4c04e6f9cde1f2237bc3a90dee470a76fcf3f073a3d2a76dc38f1ca53ace21890f89c833acc7204e8f9d1e41ba759c3a5201d3a3e81b8ed1102a3e82745d0371b6a0d7483548259fd238a41db8fd8850b2094464828d05093a261ab944e9d0b05fc8ad82089cef024c3df47f788a61fda73ad26704110caea1e832b202939be01981089cdb019c1e84973931e259413f89729cd34bb48b347d78fae39a46e383531bc139a61ad8361212536767338d9906a63672733c35b06c23fc2732cff520120d5c6cf45d59fe2175484a4e6387ba0cea72cd167241d2f965b88ab50b522dba5a1cb43161e2f945674e57ab2a48ca722c3dd0671071e0e881c71ae938fe00e809c8c7b18f45214e1ba24e06ea702c16521392fde2e68bf69c0301040e04d8b8f8204123f0cd8b0fc247a26f5c1470745375e6f790a506ba442a6e6c3730671362e7288e5d06a235126c1c44f1061358641884532435352eaa08ba48fc30d643f044a7894e2e7268ed40100a52f965e28be49a370dbc1b983f1246534660bf81790215345e05094789a2b10f42298e8a9a273804705843b1c0934368748ef286870d0c7708d63068a3baa1a1cd0d06ba0d0c6ad4d0d9ab20d4476a4d0382ca4eb2065c0cb0f193396a9c88be95672acc6728da7067e3692672c34b06ae40a24d8c1d51361336657e827f16dd332e0b391e91bf20d346e84ca99d1e538c72c4c9583be0dca63dd1511ca5317e919836e89a712842694c55830203d4ad74c3d82fa05e40af4b83829e05140c04b5183ba487a409c449237216ec367800910252c960c5873695d70dccad6453ba83a174c29d86c6956740f46d58345205927560548d428ef700ec3bd49b18a224ab24c0c03b0a464e1248ac7cd0301242e05e80228707044c2f5838291d747c49b548a98f6e198a451c283119101ce0398022911f448c454847b14fd219e1078219149d2196455820d11e111fe387847e90b7216c46448638c520432430c8a311ca0834445485fa31247448d9485d805a242c9dc485b959e11ec5754859aafe518242bc123023e008a429c1d128f114ee31c853a90a336bc1a2903e909f03c40c0484d8f86022a425c441090121260798106908f0f0c9194845819216849d8484388ae4f4a3fec02b07561ff241fc50f229520f628b92529077075429193989073093ca07483788a60e048e48302906b50ec09e81809067116c9994831906220cc782844d1db520ce21a84371dc920c677f8f0e905f026c9e6482d80da0602414c49d0719209e09382bb057245442f795de904b27ac4ea88c905062762411c1110bda0e0a410c18b2419207e1ee8336903b30d42e0481b8a0213ec2aa481986d614a42a9481789f6154a40ac5172431204e32787d09023165c9b0480f8a021712405c1cb101520360ee93c490170d749cc875a90070d3c4014809a35e1f42403c51b03b646d22bfc52b0afd2016294833a9007119c3ff935926552006295855481a700c406947ff88ce461a3fec0a30ecd1fee2d984f123811fe6288803106291fde61e91628feb11ec61f47f3831224323f8c6f10d491fbe14485a90ade44da3f6c213043227323f5d31925991f7628d87dc8fd3166428985f50ac216cc3aa86810d26) (ReplayFast.packedGroup 6 0x2c245d64d139a2a344a580c9f7160209fc5c74001a7ae000268acd152b0a39821cbc3a9072e40aa6a5c94f00f6222257acaf5144531a69df8c18838f071c76b430986123f92210c0a108412a864ea88c915820a0c5504b29a71a447254fcd97014238a20e3c591038d27de4648abb05062a7a42dcda5014238f220fc0310056355a140c0b30fed071e31682810a9a47ec20f818b038e2a748e7848b233e452a0e3c1c723ca564c315890c883f0a0430f91fb038e1534316852f083e235c4fb81f705ca18ac8e7941b057a05948ef89d510b527de46b897f0c3e18ac823441f8c5a47944fb887f10e6233c47289051172241c0c385cd083e0bc252fc3dd0302207c04a8022949b0f740c08069004527566a5827b05122ca24bfd29d014a27520e3c1c70ed7062c0438e6e838f042431682810a9a071c8fd8a9d03f2081446b81fb0c3e18ac63492cf12fe1dac7b78f331f3208041308a59149a0a2452f4c6983f644bc8c2497f85de258c4bf8c6916111dae054944515263dbc1008d6c838f0a042a681c50c5a07ec0fc861f0ed636740e34e65802609025ccc089010e22a254ecb99153932a65bf9045156d20b6034882c953b232454e828315691f8666587e107720edca154b2386660cd427f93a6943732a450d8d4f06b2351250dc35b06ca39722b8c44d0be615c24fbcd9d1cc90dee1bd89f6943328844f6cd9f16463fd219fc33f1ab50dee4f68a1906f6286a4d8c35d1361401e1e28180a00b525c81385f72041152e2a582809e8340b4821839d20a9374e19f8dd29b870edc6e14e6d80c239b271bc3b71c6d1d5e6bd82011b0d15c62b887569e4f080444d4d41840219da591c3451ffd1dae5918467251e1daa43fc87f2ac621c23b5cb230ed63d0259fcb3f1a813b5e0f082809c6f00bc9c54da18ac24e2a57ac3e3112528e68b683109393272451c83b5076e408251cce3b076638da4ced1331c7a40dc1dc903287370e6c80a83b320090e6e7fd90210736401a42cc41b228d15c68b68570883f4e5c5a142818c5618b468c8109239e0a046cd86250b26368420f8859040e187c0f6899d15ea483c8f4828c90b34c648f48858933b433480c8d9f1fea0d7450e42818c5618b468c8109239e3b5c6cd86250b26368420f899d040e49bc30f81ed15ea28e4827922d05013b5e315862d1a3204248e78d9b1b3218942c98da1083e3c9c103926f0c3e07b457a8b131472038c1728ed695eb43ec9488b25009245148d287c1245a2bd4aa14f279b32216276bc4671779368620f8d9b15370dcc1b783f12632451468c926f1cad107e312862d23f60a1420f8d190412366c31688590b7b36648b49018883f47ec3168625050a366c19e8583083e366c6b5859307e20fd468c82090c5a042431285bd0c7a038c44691b509ee13e489b801723063b5a2decd9b1ad634648fd8109239e477c59280bf02ca4de4079859307e20fd431692dd0c3e46d481e84f905720e2c79e8fdd1445107e80c8a9b1b3e406c793850d03f2107c33b45b78b6e16f42844d999b423fe41b28d989b430d641ad8da0a02b3fdc1d08feea01353c404549c99ff63fdc1dc8e2a813b01ac04e485990b22722744c925125e11e449e4d9ba3560422184cfd907663fa20e3c1c71b3e3c9c01d8308838f071c80a4b239fbe3c946cb8fd91fd200ec054957c86133fd480d9009061202a47444a219b3640fc6cc49c99392222a428c8512061281601a919a93b751f426a428d851a28144ed8289144126761428b2310b628e41458287174925fe4bf899ca2f3222c502821f143d36e61b28db8a2eb011c1b7517383221f228b7c3d107f1452e2948e44851b0a345b7828b156945261e7809924c538d6a858e351bda0d546e04e3586c60d5c8514a9b9b3e40647fa835d298e367c79390191c6a3fd40e78a9a8417026c105513786de0dcc1f8833aa24b0ef41fe511b8056013a23fc6cb0ba611fa87dd161228a11b26cdc35b0682366a874c0c50575396e228824098db0f944624c39aace2e025a3caaf058a2bda569c2c1059e2d3a4d9c3ab206d26768748b3b05962eb23b5c76b16e20b4c4c1476b859e0b344ce453d966e0b245d34467a6422d1c56943ad88ce14f21d3c76b074e0eb21d8c3e52aad0eb61d690ab0762396a1efcc6d127e0f7c61c478b8f1626ca877c1251e3d126e24d8ab712d20b4456e449b89362e04169898489370b3424d50e992fe263a873d3bb232d427e0bd909ea01f05440a381809ac313dc925483180624942228c0c1201d10e66b0883108a210e286fc6270c42170a76bc38f1c5d343668683a5076e3b5a86ec4c50715436e2b78c4aa1af14141c542b3a8e2090415981fca1ab11842318c0b09224f8285ac5e716ad3c2ea348f0b21693da67b484628847124421148eb8ac223aa571cae307ca0f5c45e4ae3918e0f64571500195e656cc4624a55817a54f24e2ca5513ce220c10b89c494ab4004107821d14a94006463821111353fb6a8c8fed1ff20d048004fed869a0d647f64f0ba8d23c2c2279112a1a74bbc63d50bda58242f285bc62707f928de51b90b70436544a850c1ef2141434603881fc928308744a050cf921a2fd41ef8c1487270e4c9b450bda77624e49b44a37a17a26321c9c9390725205e280881693fb10d487d494393fa28241628a369283086c47848979282))) (q (q (ReplayFast.packedGroup 6 0x22bc4708a9304261fc2457ca93118a084c560489ba30600d42e44861a3060fc41b7833b09ee57b2106c3f1041a20ee0c583e924ce398c779850110c10836312862d08c2118c1fa842b09aa3e3c7b08cd9082620ec150820d2182421468d8208907718941fa833d052a346c0b2903d05720bdc44d883b11c1083644682151872381c6f9921b115e083447a521b8b5224fa61cc85b1be62792569cad318713bf600780110026201486a83cc93673bf44d952198752354290bc497071926ce4d98e4ca41b37bc0e48f56a4173de402d8e5e9a7b00bc69e4df3841e08645394d779be607540e58d769b77371c6dd83a51a89105e00e84171ee9340e9668d02a407153c1b951f383564b2262fc1dd18bd47c602391b11395476e8ed935aa3df2dec48682131505476eaaa8a8493b7276c1724c2b89ba137c61551c981e2490a8e2c5e52499470e92d8108970b14fc296836e9017144440547f1966e2b04581822b14e62e545c28b030b021fc4963495192a22912727cdb303923cda4c8c991134226fc25589ba9c0f4ef4449493d8316151a1afc35f16f6381c486435f85ee0d7c49e8ba51c0f084c549489b91920d7c56c486790ce4e4a42dc883116e083444d483b90b620ec7068e070a46393a41dc41f25a2028441d8d56a1fb43f46d851af81b61eea87ec0a11c9143a6402836a846b08d487e4bbb83922eea405c02b10153ebe0e58fae9d6745449474859898a21626f5c5971d650cae27d832a861b145c1864bbb8b122eea0a1c1431bd50e0e2578382906b00cc41a480b8a46202a1fbc34d07ed26c601589b0879f0ca41e742f5a5860bd23e6c7cd02c1439e11f90e90479082e873820a9cc747641b792491cc5469e14a91baa32f4f944f980f125e1463e84f924295bb085c46c4a0395ba2adc1628aaa93fb133c4fe494d929a280c1638956a30f0d9c1e851798b4e284a40cc81906e545d69a19533224545a60ed83728bab1754848513786de0dcc1f7833aa03f408c80b85d3203d3e768ba810a96f300dca1d445188a208ea4c8d4f91f392626045806300c245624c2cb79130912b62568989132144ce4898b81043e30723bac77505c92e8610f9490895b12b425b8ba0a1fb44bc01149898956262287bc1932491439647b93711491433e9338206a19b087c4c24b5f96be0ff2831c1ad0b91415e0099001a76214049d94fb787be40021e7c7df079d3eb60f68f988c630bcc3184f599b1a3eb41a28fb693a73c049a948b19162274c52482171131277e89193430b522352442c885110e2f1444c440593be10141aa83571bf5235646a95309497292c04b809b06693bde76c8ef706ba35726f9cdf303923d6281fc0a11ca93e7660c84ad18cd37c6a9284629bcb37c421d8de492ab498c007919a9297252c4aa48d3927a234c4624eb59d6a418c784824b1f9d3e663c682029bc7378c7649057049e3e6278ec21d207d35f60e581d51af920ee12783030a2e3c747cf883b1b113ad675a8257049e3e7275aceb5049a3b2a470c93d11a724fc4698bc511c1425e58b8c1716962f1460c50459de6218281fc95f041e254a815c011033d40865298af3042e231280dc21d041e2a426c5c0890a8d2d860c98d8a86bf54441af85d31c962d8481a4e3fa2fe50ec71f80e69abf499c1014d139abe0284689435f86be40e24b0d34312c221fa80ac36f07f53d1e0b091f71e8d1e263c483729e7b45e479e890304362392805d2b32776509a5e7cb65179e087c47d50079582087c5794ffd95b63f1e45d821f156d3e960438b338112008a554c08701122aa255acad1156a087c45c4aa983161f0c2a3496795522ad416189668953483c8b09352894b1294254498796660b1c4c34e4f9c9e350c7258e3d1c1a143c015880a9edf19041024f3d843a08645b64ddd9bba3cf447b821d20153c0695995ad04093ac69ae82049c6b07648d34de39bc63ac412b8fc69bc7092c1268efa87630ec486740cb840605f40bf80ca98b705f40bc815a986f1e341034bb9a7a24e941c8496386b60d3c7d243539c6a0d4c4b1835906ca36f24b1c35321220d6c6ef494d85a625323c4c3ef18bd10166e4836321610bde202896305ee1e22202c2f7080a258a4a6c2c912992d7e3ef83d087630ec448d83d712750f7e1ef85a9186d1f7e04a87de96ab2adc4c282c7166127f6071861a92ef0b044bb49e3856e4c2408f913e93bf43cc84a835d1bc523e65b18bb9043e23e206cc0d9054111de23e847718b51dfea08900686c31e2c082435f8efe393a1a9c36106a60d7c6e2478b829a05040c0407386520f1c1e180728a7b4a3c967401b919227a44f389df13ba278ca52801a88d300649d94437886e11a222fd0e517220b045aa443788be14f422684368a7b117c4fe90a6896712cc29e82cf05822d7a254c78b095139be3519304968f062c73744b3968e2b02234d0f708d242b421790fc894b12a425284b31375129e2538ba6914b22945ff4ed793e608fc07681049cdf058c8fb93e48feb1fd458940c7818e561a21bc437212d31b656c8c6d15e5398607186629b3b0e7c1db90e29a2b1f0c3314a39829e05149cd4575947215d25ccc50127ca48b2590d1c71b8e0ee46a2440d97321032580d58324523c0421d8ee08a9751cc7fe907d06a242c20e3ced70a96071a4fbcb0113ee0a2413d8b209613) (ReplayFast.packedGroup 6 0xdca266c6810d6509d63c5860c80d30b8c2dc860d00d2053c0aa80df810e362a034c61d05c601a406f909f03be198a034c2e30b72183406f81fd2826187c310812b0c461334034827501321f0a13ac17f0be20ff472981fd0a36076c0ef8275076227f419e874093fb474c2a889f30a523e4c81944cd81be0b8c2dc860d0c46187c4fe84cd23a6146c2a881af0a52122c53f49fd81be0b8c2dc860d0c4607f4a09861f0c4217c4095833d0faa07f40ed81df27961d023ead187079916e63ea82e316ae44d406f81fd0b72153c0ed820913fa4a8c7a349fd8faa27f25abc2e30faa07f426393bb01be16e426787d505c6187c31085f10256076c0ef862303fa153c28c854325463bf419e8b5696bf14547744b578e8224f696495288e830ff41d88c7b16ae2d7c3a0902d127a3fc23a0c7411cfa46b40178d4896bf3a048068de10142235a3a0c4e90abe1d047404b57a006410c49ec2ef19511f5606f80870112062c0ef87c88b73187430f85b913fa2e4a2dcc61f0b72133c5c945b98c3e021c04485190aa20b8c0c585b924121f540af45b981c62e4a06fd045010e022430f8621127a146482e81490b722d5c2ac85530a52037c62f845924c220648ca8b5e98bf411482e81490c3e022449e80870b7236fa06fc0df1b7d16e62dc87b718bd41768228089127a021c82e85e511514176171861f208a022449e8519010e18845ab85590aa6487c3028529241220641fe87d50f06057c011817907a2465442c8dbe927b0b8c82280890c1a0554043893ca08b0b8c8d5918ea067122c56450179b8e07247a247d582fa045c3ea4f4783163d1a602c4dd09b630122dbc5670b6d404eac583148e830174774467d8e8219f2808c42b23fe10da234c4fb09ee11a49d84ff782ca4c3496c481185fe20427e1c7c124cd3e76a66949e9f07520c586834f06b641c41d28e5089cb139431583fa84cf099c7b0c1a125913d261bb8af89e6b43a41b94f1f9cbe0d6c6a8485f86ce4f0a22ec45d10be46cc1c485ee9dfb09c42cf850883d315840f44ee9805e4fac9424e8d9dd23a3201fc527007d3bce8088ff7202610bc80b4ee99dd252c48524eeb85de18b44444ee9876a0ecc7484ee78a520d9c89444d78bce16442ac410785ca135caef915128f9030e8ff84250186041a589d38d27f91fd60ef8ee688ef1fd423b8b129dcf076c0e34e95849e510a6e7d14d27a92616898835b1b9d12b625689849b9f0d046e74e63a8b2514a727ce4f03aa072c6b6453980a247f429c4e418826264209dc13b1b69381e20e84d69be7414c8168f33101636aa07dc463170603ec8224699825a397a31bc2fb007a18da01fc201007e1a626f8c13f22ad36fe40b93349b773d242a64d9d93922ec26a3c4d72b61336623e8bf698bf042c2f2880f233925de95885e892cf14543b3488d92ce22341668976987310c46df4b93a3a64cd2585d05f16152cae01d854c961b351c6dd4a558076365a4f1c5610af1272e5b28b0d05062f42470c049004501be037838e901f13dc40746578cae0342457c24f20d9228e5c988a32162144c85748a38a1a143c859489b9bfa095c6b2483b90763b8a446d5171305219e1a28ee690c3278c8eb85c09077095c85945798a2615e48b69162904f0d4c997848a8fd709ec1448b2a8fcf228c551477580564c3c88d454da23600ac9bf453b821246ac8da84f71f390d7e8798f8321e23f0c3f490528677125478f42b19b3a0e94843423f802e3baa106ce41289906de0638e5d1d320ecc74a40c7818e42bc1da9110818f0ee41db90a8813b1764a6f406d8c3e0834072806d14aa038c04e862d05ca0ac48ac878d0fce040407f862b20121f741b783dd121601ac063829502ca1dd422e40c781c646d427b833b13960e8c446406d841a189431680c700da164a063c3f5041a038c04e862d07e206dc6f880ff02020394172862508ba402411f854d06de0d7c0ce81f71d6240f478f80c686bf049c526947c847f039408080ff05421f743f541b788ae055c4ed91510ee90276106809d0fba0dca036c36b01ba039408094d1054214fc06c9319036e1ef461b87c100da519204ec20d07ea0fc407180ff0202039406e809d0c5a0d7c14a8165047608fc22e85010a0a13ec41384d486bf0fd431282a106be135422e918923664b3419680230246293415d435f8b220dbc8278127149a4f4204ec20d107615341b781c50c5a0d7c22e80dd01ca040407f80e307e20fd42c1842b20120274209832d1322008c29d849b05ee4ea41d1453ba0ba40cc8348db10a76419204ec54d06de317c00a809d12720ae44c88123242e0e8c24d8f35206636c44059064813b0274063c3a323dd0276063809c907718b41af845d041a0374072810101fe189415087eb06ce4b3443047eb86de20ec3f5832d2b5630dc774802286bf083406e80e5020203fc07183f107ea115c26a89390c5a219c14f82950a9a0dbc26a90091396317c00a835f092a02768ac83dd0139219e07f862d23be218631282a10fba20ea106c20d0c4a534430f88610c5a0a849669549242618ac8f8846290b7219c42d4861841a164c8cd90851dfa0daa41dcd1b04ed083630f820c8fe340e47cb824f1d8508362c883f110760834312862d08c2118c1f883f507a609e426a8f610826226c430829506de059418b81f928fa)) (q (ReplayFast.packedGroup 6 0xb441188225061607fc13481bc8ce70edc28a8746880f3c4c2038ef50abe359c2c18ee5005614541ce88030ae9101e78986ad0b2607e47568561032e18ac01a806701163c442868d6703aa160c77282f900560d7436083b31e1e05140a788351dde54743ec85210e6a1cec1de86730c6a1b341c69331062612442038f04906b019c1e183dd071a0fe48cc849109fe3dd488c46ad9e26359c2c18ee50d5a164477d480386b63c223ecc51103aa4ed48a9951c895307fc25446ad8a2a0ea4356802b0aea15840fc8eac8d5b0d5c6b340458fea164a020d183008201145c145b7a4c6071a0ccc19926ed09c691982708a87444c3608df688bb02640fd8fcb0569105614f85c2851f0d6c28a828e8603055430642b587360c04a18809907360c048c2813d0292021c3e183dd0d590266019845d236a03fc08084f70a8620d404c91af271a1ef204cc45d01320a4c1cd81f9040a0c0204cc1fb08ba03fc019810129e207e41cd925b0fba46d427b84fb0a8627cc41a8e01109a20d40be82b500320264021933306de18342728401082a11cca0c901116822f4c56582c91be5150e22e8101006603fc07190088a7b0914129830a88bb07ec988839b03f234641038300873716dc22e839b0a7a48b42c981f9038e46bc8c192570a8516de22e839b0a7a48b40fc859303c246bc8c185431a32081c5c281c28a87274c3218d190c5645ba29ec7f50066466a22ec7dd0b2600cc07f810129e246048c2813d0f86036c0c083dd0fbe0dbc27283f8873707e40fd8033017a117407f8101073653c48278023251e460a22ec45d038d13263fa81e088bb473c68c81fb017a07e401987bb2806190c15d93e7048208ec8c48b99209e187c27d94bf109e128411c819309aa11721cdc03301fe04040fc81fb052a1322180c1f903f600cc0868301073603fc14a8101099314f4804439b860202f40fc81fb239e346415d823b109e064ca944301821a06740fc81fb09923bac77f8f471eba076c7b38ebb0fb2190c8e782b51a323d9c7798ebb0736150c2a88d610a5218841804543a6ea04342a18367100616dc4b0439b87360b0c8ed8fde9ecf09bc8ba4ebb8c1a3aec46a4f5d9dfe04347ae8a7f03c20dbc91693529ebb3bac0fd833d06a6100482f862112c13d1e31395289e4b26345d088709dff3bac4c4c03313113bae0438f251dd604340ef8149027a00cc06d87c30fbe0f7480a8efe9dd705fc0a480331dd53c960438149027a00cc05c818101de008a401cfe31f1a365c7928fe110063f6a542d35b26be2a12264c1551dfa132277fc10d03be3d1a264c15509923bfa7a3c37306a629fa264c1fb2a520554264918111aa258403080630326213c8ac86272686448c8ba85a91fd53c8e05f94809dff4e349994efda71a20ca775d4f10f913aee8028feb1fca17cc7f44aa591922a941418ac682eb05d40be811b16f136fe01b93e708b61474a018bd125d12ff601793ee96930ef48cc429d9b7e062ca0b87871c4e499c104829c962b300c5fe8b49162a00e45fd429d8f0e042414e810c9c4f45141b74dfb8316037a6c5c18b242a362c8c7415f831647640af4dbf8bce04226d9ca450956288a5e8cbd11b2b490c077818b155249025e8cbb901fe038406d92f10f1a0a7414f862502192ef6070894297732ee489e82db16a92ee60c580e103e21f225aac11b0a7a0ad2555ca4b25dd10fe84e90b3087e3b8a52aca551e491a6634c8ee294d3049421349b393663bfa4d8c50708c22f424bcc6210c4e170ca53910892d3250449d4967977a074c0e88db285872d541618979058225a2161c2c3059a2aaa41ec453107920060ed880090bf217c0ee92b324c5214e1ad81cc8e9300f41a295b886170c2c0fd81f71fae389c7b3800d0ac2365401380a126d6194432d86810e92315ca2393471e4607fc4aa8fd48d8300ac4d845658c9e1592185cfb50d824c441858e2710a63f5450281f91ece076c79182011f461b047ca82ef1fae081452782511d76259c53448539f6a1b04988830b1c4e3f5c3608f951f460bbc0fc803510a6187c31282b705ee021c8418ca90f6e259c33148539fae16243608f9505de2b0c1288ebb12ce2df2185cd95061600347eb430b804e3e8c3608f951fae02840e88fb50a2a26c47ea851b06163c8c0ed8eeb1772214a185cfd7004e3ed44d88fd50a363e8c3608f9503a202840d0803b038e513c19e83451f7614a42a886290c3a0c2c040812b093525560ed895497730cf41a285550a523eea360cd950d823ed41ad8fce8d833ed47eb86c10fba3f546ca802b1362259e00683b3073a389c7e98cc51f7d1b066ca8fd70d823e8c0fd8e27001a07dc7b38fb500b602844b346c19b7e00d44a18fd50d823ed24a1c1df23351b067eb85151b7e365436081d91e46162433b81f904023d9a360c035057e3aec01495ed03f213e44d881d50b120ecc1ce8fd31f7e019c9a68bb9232a022c36084c524c2250c3168a329b7f3aec6ca8fd71c4e00340968fb50a2a1d44367865b014202026bec4912775034e224835b01a534f628a83a906ae15d24d8c35d0b1214344d884ed0ae9317e62f8dfb28aa372262fcc5f06b60d748864c5fa1620d948534b9397260b4c16889d897272524167894e96af35f47ae49fd8c5a03623a0c3110ea234f2359c5c50b3a3dd22dcc36f0786) (q (ReplayFast.packedGroup 6 0x18143f241e58502077c4a18013001e28143ee81e5057e04b434c8b931aa23c7ca0e90010d9e385c327803b03921f420f2c28103be250c009800f140a07942258b931b6a40dc726813b108a400479c80a11655079614081df128600940078a0503ee0794186c44b1b263ecc7128f6506b6145c050805b061a15343298fc5007a217c7dc41e583ee0a0422585a50fba077c4a180130022003c50290010ffa371c6a88d871af61d5c02d84d7107a0794362807b0d021cac0f38ddb0aba4b046058a8089af0cf426b87d683cb016c41e830d126a1b146f08f4b0d0218d477381e51ba20a8c3ff91891bcd1ff64a1800f0026077c80081f708960094502880901421ff402d87669013397c78f8e17283a00ec0e488088ecf112c3fe8653009a3c7c3b38e168ffb3de478d835b0ecf145c5954653889601341ad85170ca636ea026cf45202e00ec100804d0c8a1a048a681e709da4f52329c44b06b6145c18687671656285c1cf8ee71e9d0a063ee81df1286004c0078a050a3637bc8528e91025a04bc830910701420a047e690011eae483401d87fd221e4554329937b067a520c29493c68ffb182c3f2428183be2814748812d20c207dc7c3805b032e37bc09791070256250c012800f0fba08a4140910f0c16471431691d920790a060598e91214a194c229824f1be61ff414090c721d63b9c0874e0b88a6145c9cf4e01867a155429494829bef188c16142d78bea0b5a6f9c2f9007a0d1482d4d7d8b1a089a41fd20b00ba35f484441cf839e20fa6f2d03706b63a3a6ecd2b32331359e03383c301160fe42da838c9ac30f0c8cc4d5d83be4a5a16bc2a505ad149e01e852703924f5268bc3b70d0533b61fc806d07f903ee0a7806709224d3421390f50a0a03ea61dc03526750b5e16b8e94973307648a24131973204c40968e9697333934097906697273e840968e24970b16648de4a179bc2424c5958f5290cf43b47c08fc121d61fa482848458a26145c81b481996ca285c10c88fa8ff73954096902c8d0717d428987fa8cf3045c24b8c3b227116ce2d984f10af119c63f48671211119d624588028a730d4401e8538844b3bdcaba8ef706c6089219fc33f06ae219a19fc33f1ab916ce28985b324761d8a051c0a3004e193c32d804f000e45f2331c02722c9162e2c58d3c8b8f0d6c765454b9032146c1b94525a632498c1b6434399ba152c12b8342899b09ec115825885ab14ac10242b1879645e487241a58bea4392082c59f27d102c603587df071d02be05e940327ca055c75987df232d029e0aa8efc813f027c0f4405f80be04141d0839d2151017e08283a5073a397402f845d1dc1017e082839d074a39740fd9035019a07e47bb805f1ff20944053851d015e17c40588fb10cea426c2ce84550b8d02c628e80350b3e53cc0cf86290c4a439c95d9342815f3fe40fc8f7705de02bc15182a51f624f7c0608663271902be8ea84cd05a9029e082839d074a39740fd903500be3fe412890b11ff2428c2f4932c813f0a8c8c4405f9b8a09e40fc8f7700be065c01a8cef19da0bf401482b1280e4c947a181c500764ffc10086870d06193431f8679009a02bc05880b3034a068c04f80a702e6149497142b1a06a07e47bb90b10ce23ec485182b1213621140b28f4304be00ec0e493ff04022d068a781a28ce3095c05985990ce12236ad08686856302d412b91cb22d5041608282b11ce50416843851508ba3bc486c803503f23dfc2b08ad31bb247648dc86c50d0204140bb87b701e201640f381ff04023d340ec8e1a820b421c778851521b237648dc86c50d020d6c0fc8f7f0ac200d49218105011607ec0c88059209607a40f382a3054a08044468fbd1e9a38d41b74ad388ba042253fc4e10c0a136250fc35b0b7d0cae282832a83330bfc0cc4a038a225472429c02b10a5105e00984168aeb0bb44014057812a015a091c123207506ee10381ba856714542ba40c5818a0aca1e7c00f079d27a60e28f1c92af55c46f24571876615c2426cad3140520d61f283d9178d200e41a880316d520d653f862b2a41200e3158a7e900317ac48447cd84f6233a3a3c18b0f9913f614f85e886ab03cca7884fc86232e4c50a89e9059a255a112cd6306aa35620e6cee51e26073478882251c161ab46b342259ace3c4c0e68f110b1220043a38ee50a2a089436081d502120ea41ce83b31df63bd478788030626202c3638ea50c7207649c18a1f14663bbc2dc8f690f664c620e6c2251ace07340e88ec1038a0724752851b0bce487a0e6cd6710023b947898515039a382c1db8d16839b3c4c28d8ee510021d1c28a883506221b3c32795ed1ace20043a381cc906b359c40087471dca3c4c28a83a9073a0ecc77d8ef51e1e200c18986cf0c9e28140e6c1db03be0732401c42b0a0e109e9a684910a0a43d4213942d25f120067848ee506b6359a0e6cea5039a3b023a3cee50056359a3a0c589224a1f62339c51b1001101e1ae85110ce508966b38f13080e382c1128f111dca1ab61db86c0844b3c4c2038e0b1ace028477283b70a2a08944018673a8ae08c60038766844b1fd42c18f13080e382c6b3802701423b943398ead039207447528ec10a5607dc7698803080e382c78983b70a2a359c05080270b061d042ba87670d8a1b3c36484f100161a4c32d86910e8602042bb82d30596) (ReplayFast.packedGroup 6 0x3440b181a7026202840f28fb3049621b20d3d0ab206e42cc306883b0bee25c2098c1df140a07f2068c0a503be40dc502813b01aa1f74068854d1f66092c72f8dc70142463c43640d1814a077c81b8a051cbe371c09d80d51286009400787dd216620ec05083811e8a15fc406825f1f6620e45c28697087e196441f807c814b077c50280d11aa204ec06a8943004a003c28d80a503ee361c02d81310bca069c1178df5076a4cfc5fe865109d21a040f381ff24c61d5a117c9430026285c140413183be28140688d51014a07dc6c3805b027603544a18013001e37f428b845317fa471c7a583ab1bea3784098824f1b2640043ab92c1045e0f14a77422f845e21ac0ef8947043227a4316895a845f054416d900f04d61142098c1f701aa077c117875725822564170885a814b03440ef8a051aa204ec06a87dd1b6a04c46fe889b08a608bc179894910da029410e8de10b2225ba179cc5b05e608244e242f38c5a082442d422f827603544a18025001e15fc406825f170a364a098c1df140a07f40688db51aa204ec06a894300261f740f28d93049604c48c7822e826317940ef87dd0a36487c09882f2845f21b405285911bc107962a693df0fca058c0f5822e834f10ac21e85c50b3a379a068c13b01aa077c4a180250fba079406881a7063e0c3426b80a1061d135e7ab8eb5070302840e48882861b079406881a7063e0be409d80d503be250c012800f140a07dc26b830d0166194c1c08f571f0e197c01d8660861b0c347e644d7a21e0d6c422431f8bca077c3ee851b05e627f409842f392ea188c06c41a781a21f740ef813b01aa250c0128013140a069c050830f221e15349ef87e50c361eac117c6230c3e28da0d3c94301a207940ef813b01aa009428d851708a602841878f57241a00ec9bd833d2906380429486250aad03460f281df027603544a18025002628147488f1f1c2e072401d84490fa2204c322864b09ce145c8a6915f1d3a069c068825f016644fc71241e5827603544a1800f03be28143ee857f101a498c12f81e51d223c7c7128449016616ec2758665049639340fb90ce83cb250c007880d004a077c06a813b01420c3c7e6851b0fba15fc0f28a0516b208bc0fe82f310be520c41b430f86b6112402742f383be2814746910f0503182c2e0422f8142250c007857f03be498c09d80d5004a1f7428d90a1045e135c027c281009e001c004865700f90a06325864922be1954afa80d0845f0a048aa41e5a4c60284040865b0d9e458c0f2833d06b6488c2f2910e83cb07fc49a830f0d863e1c8aa8aef0b3a428209dc0d503be250c012800f140a1f7428d8d651dc6382409d8ea30afe498c11790a101420794040865b0d9e3c1c1ad941d061e0734140c59d15dd08be4a1800f03be1f7409d8ea324c607fc5028e091dc6359406a802500223aac02d92b31e0e02841ad807d126a19446868681071e15740f3413b845e1f7409d81cd03be28144a1801303fa08ce50b87a6845f1f746b2803b03be28147048943004a003c28d80a1039208bc0f2c0a1050104ee3ee81df1dc6145c2d28d65007628147048f0722aa02840e487d281ab077c50287dd01aa359470480a1027504c60ef85e5026104ee3ee80d503be28147048d6512860094007851b03ca3aac140813b1d4600ec0e4822f9dc63c1c1ad805128ae193c28b86cf039a0c3c2f2842b29822bba09dc1df0a361f744a1800f01aa35945028e0902763b440f28eab05023b8c2bf880d24c6097c75c90a10b2a3c1c1ad82f31e062bbc05b87ad0d8a1a4c11982c7045d0bce2ce81cd0bce093490f862b11890a067718d0d0756454477c83bd26a2179c77682811d46498c90f882f24450a061a281c9063e4fec3a441e583be281409d81e303f904ee0ef8a050fba03547048ee31aca04ac4a18011001e07dc75580a102763c1c1ad89351a1a0eac1da8ef91e1a3b9c77681e51d46203443c84950c120bcc81e41e58142072429394010e9104ee0ff820124c63a8a06ac943004a003c0ef8a050fba0a040f2822901aa1694395813b03ee194c6a88dc7049e02cc40a87f729061f5c7738f4a8ca7093c05987770efa457c12f86cb2b3e50744048f7924160284329413b9bca04ea395c24f025a1a6478f8e0a81ab077c50287fd01aa1caa098c605249903560ef8943001e17943ee802505020794502813b026208a4095851b03fa03542bf9263243e488c85092050b060cf42ce860515de4584316859105ee41544d9897f1e6a1ebc81b413ba47e36d206ac22901aa04b40508f39206e04ec01d84490eea42f410640d58166393472f8f1f1c2e092c224803b039203523fec1e50452077c50287fd0f4e3a723fec1f703ca08a414081df12860094008800f140a1e9c6fe90b31f160d6c050884524c607fc9598935105608541c7859121691e9e30385c18bca07dc28d81df0b8247142ce8c350b220dac4fe8641a1f619020f2c281128600940ef8a050a3607943fe830b1b263ecc7128b930bca0d6c224812f03ee3f447b2860b2b3a065c02d85c108aa165461a8fc9016a43e47dc83671f8a0eac48c87a68ffb0a040ef8943004a004c0078a0520021ff40fb84d7142e3a744228dfc942f4f7c16e87e4908b42cc7af8f8b089200ec05081c91656013c2738dcf0c891ff6098854d0e5741bc0968e9c8a9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7247a140999b8a072c6b7404d838a090415b8e4f009a0bcc6a780991ac50bce0e281cb1a7e02646a942b7856e072c0fd8d3e856f07ec6a7404d8482071402682b71a9e00d4731932516ae07e42fa89e31b090ade120851103961fe469f86c90e8607e473193451ad1013612081c5056e072c69f803503f257b473193251ad213e42c4839d07662d5c2b095b51ae235dc2fa804d00ce51046b942b7848207146bc8d4f006a398c992805f07662d5c0fc95ed1aee17d412b8d8509f24b04100919514ae130c5284241838a478c0ea81c9005600d40fd8f371eb6067c99281f909f213ec5ab8f190bea1fa42b08f210b1602647a88ea10af2017c1d99199232a35dc1e293d11cb650b412042818bea47042bb84f10a6a16ba122c1d908d2067a11ac17d078a1282113d35322c248ca02ec05d0fba1634113405da4b63fc402e81f903ee395481682ef1b7a028411a8fa9048a3f2c45b4235a4b600dc2cf93e5032a450202ed25b038a3dcc02e8235205a07ec72a90931b7a46b40508fab04463cfc0ff880721221d4c83980490a5a4d4c140859f27ca36fc15183a711d50a068b38dcc80bb3dcc7f8925b038a0a0481681fb1caa424c2c6928b1e7e36f401d820100ba097c13091411f510a067b98ff124b60afc17782811f520a9412282b71f962a9a140d25b228203e42cf93e5006e215c15d4235a4b600dc15f82271fe20a04177859f27ca450405e8fcb032a3dcc61b804514ea080479f81b1046906563e281b10329089e92d81c5006e1f74a039091192a0d4c6de8f3f0a46424c28693671a8219dc39e8f7303fe1a440fc8575207e089a140cfa9057e3fc41778245008a09ae7e58ac284672d1ca01422f90a208b6116834f06823692116c39920510796104810c83874bbc8a440d19d8603446ab41038d0245347d740d18b8e3b4428a81e51d9e1ab42c486c11bfe0ecc1ce81f91d9a3b1c75380d11a823a7c02081d903cd034676881e51d9e1ab46ff86c1073a3b1c0338035045a040c0f080d0820707947688ecf0d5a37fc36083b31d9a0e7476383a91d9200d4033808b028a053c0fc804103ce040c0e181b301ea31541e28a3883873b440f28ecf0d820ecc76686ad1bfe01041ce8ec70b124d4c0e18ec509fe2d243ec41038206081a0f3d5ed09ee13e46ec81be83cb3b440f283b71bfe00d44a1810881a34b0406841e59da214543a886cf0c9e196c0f28dff0142198c003911a83cb3b4428a87510d9e193c01581e51d3e07249c441e583b628120d3c1db243d0666a468a02832f07ac1024137895e17ac08981870d7e1ae433686b50e961a5409b91eb091a18048fa80b510b906560f887ca82772dd45c8856f1719047e0f5908f0576047c0cd8023025306b47cc40d5801e005c2a340d1838e043203ec2c711b101765a09446809f1584229938a809b1d14398873f0a1e165c40885310b5d00060008f790252013481b805d01aa013c7d982a513ae22d410c821d154e18b4558404f80ba03540278ee30252029485780d12166228c03e40d5809e3b8c094804d206e092c41d8fb301a34c9400993de80bb0004094804d00ba528c056d5ed03f9017602682a3009e3b8c81b80a5215e143c12b805d1f6601f603e80ad1192302414c8e0480fb013c77180291b8d017674a86930eaa16c4852404f82520004026809903f90006094804d206e029485781f91cbe371c00091b5294607540508883049a3ecc23480d51e890006852812903f2013481b86991dc6397c6e380270002422405290af06ca07540508883009e092c41d8445123e3ecc85580c9219100066e3812903f201348528e5f00ba40dc05290af06ca07540508001236a528c0688f4508d23ecc12688828003397c0138699000201f2094c13b1ef2065c6e381290052033405290af03b23d1401d81c5009a40dc0fc8e5f0d32065402886450c9218d432a807d00ba42248a883bd276a41ec0cc85930b1a16e44814195819a40dc34c8e5f1b8e00a4857852300760654665836321260664328914d25b6097c9a8908905fa017431980b3016a38147d9419980fa01749a890888277371c09480a5215e07647a2803b038a04ea0cbc129014a42bc0ec8f451b8e00ec0e280a11cbe07e47bc813b98ca19fc32690a502630d943e841299b8e3b8c09480a108ba397a094cee3033a04a409d909d03b23d140e2804d014a0a5422e91411cbe04c40fe413b88b2167414f85c482633ecc8578dc7007642941b295b90c8a45349f681ff0c921a3c31a80270ffe066483d805d21120e4c2dc83c30aea35f2094cee31b8e07647a281c5014a42bc859845d1cbe028406ad0a501a300ec1b285d32b7247f40e740ad8ba64292026c1f71b8e07ec72f80271ef2065c90580a5215e01347a281d903aa0284056923d263209a4665907b1f6618dc0598ee3236a142ca5190a50ba614e2056c04d1e8a07640fd8e5f004e482c9598f79032e081c0688ee3006e46d43c694a3015a02fc84e90a5025237ac83d40d1819a499a026c1fb1cbe482c0d080271ef2028402640a583be250c502800f0026009409d80a51b8e397c06881f72416028406a90b302623ecc8008767214904c60ef80a501aa42cc5028dc701a2250c01281f70276003c32990a481ab03444a18013046503460ef8a05014a397c6e3813b01aa250c00987dd206e) (ReplayFast.packedGroup 6 0x425c56c42ad80220b0a12dc363073206b413c83931ffa0bf41bf86bb0d360e0489982ad063e096c190431f86c60e640d68ffd070244cc15682fd06fe1aec34d839304f2234412dc31f04b50e061b181a9023e0e647fe82fd06fe1aec351839300d2188417192e70702244448788d111ba274498b8f6107f90e0608f81ad03524b9c1b183991ffa0bf41bf86b70d521aec351839304f20c8410f831f18362d34ab592d30342304496480772b4a528217ec1a906c6047c16082cf22664b9c17e437f835a09e41bf86210fe60bc21bfc241035a0e4c0d48363073209e41788189122244cc4878fc711a22f1418688dc85fb0bf410f88dc863f047c0d4822904560dfc131c2db2409047e1b18381063e098c2f8811f1ff9098e1b18381035a09040d4913307263ff4207832104c60a7c5bf8bc5061a2cc2131c1ad04820a7c1b183812266103c10f839306423ff460d8bc504c62d32207c36307023ff41c99133035a0904468829f12222f1413188dc86ff0dfc46e4381835209040d6830d0c4a0e4c30f862b182e2c5c56c8381178a2d2a1c0c11f13490c360ec8196855b17c462485a9061a087c4884263835a06a40f5824103b2081208fc24103520ab413182dd023d098e156836304c62cc446e821f0c3e2d32156c36307320ab4131849b17022d3c60f818705e21aec35181a903d609041028207034206ac0be8b1b2ad608a415e437f843e2d32131c38104c60d8c1c988d10c3e0c82156c2790359098e1b1825f07320ab4131827b19510ab60c2818711cd098e08882c706fe08ac0d482ad0d6e1aa413142ad858e0d8c17882a98c422dea131c2a9055a078c3078263034208121bfc22b06c606a40ff86a50d421a7c37886ab0d6e0aa496981e306fe4acc1788b7311ce2be430f8b7c873306b414f824087030d8c1208381183e0a7c0d643819702061c163811105120bc435d86b70d461aa41c08b1b0727090414a81ac870306a41159317055206840f1820486c7090414d81ac86432bfc10f8b18863f268c8668874861f063c2659215251a2ccc0b14281831624520d6c1a904820a0418f8625061e0fc431587f503c206ac0d6862d0c3e066c179801d01da345404583210b860ebc1b184d90f6643bc8a88ff7207a07f21b1cebf13862644856854322290c8606e8108863f0a04312830f048206a414087f503c206ac0d6862d0c3e066c179801d01da345424d862b07f24acc0f581f716150c3e120804505010b0e00e8fac85030b0c14081a91a320c3c47c83fb041256b4245430f861e34641618109048206a410481ad0f861f040ed8b7903264c4a187d25f03510c36a288ada858704240d48281256607b412092c9035a1f0c0f582c30f820c348e7830f07de06a495981ed230a4b2404d8241033a066c0fb81db035e0bcc2dc80bf00aa134c25290fd20ca419c2c4890e861f06a4964916904810c3608481a905024acc0f68241259206b43e181eb058623e4186840111f209040ed8352861b4b240d692b303da1f0c0f59449149608bc31082e4860b064c3df42fd859a0b044d192e716990bce8318014850306a4120925f0322066c3e44241863e288c1798281060a06a431192b704825534187830d178a0bf4916904f02410c7e140862f06090bce140830505e60a0412081a905264adc31182fd061a0c3c5e2954c861f244c10e8c1c861b2b6c10e88ba85fb2c6410e88d085e70a0412081a9060a188c14992b7145227bc4fc8bc513b90a06316862b144618ac9e042418482289c488821d0432306c3168b7e848318943148304835306a431681a9048218bc60a424184820a040d442b785b23f2a140c62f150509060d482170c5e24320e5c2e11f9506a606b8a848267105c703847081af18ac8f7409987862c8a041d20505ed013642d862d1389002e04c804d005e0904099800b0396020c7318589076e36840fb8d688107002c0e580990a2204cc120804d005e07147278e630b121d8c1db8e37279e1b1436586c91b4213c46b886fd0e621d0c6b482810aee2d5c2fc925b264a35dc6a98013219235cc190840e80ff18b4150400b826609040268099056e47847278d79005e01d40e28763076e1b14367914d0cce196c03f8b5724b64c946b192210026020c04080070016083c10e80d71c6e092c2768d910352097c89f407f8ec61b243a186cb0e621b3c32d86c5229a0edc01781c50d060bcc8b891c1049a358c10e821109da36448da807f09f6001c4f9825f03510ade0998d790482013404c8e630ec61b143408c5703ee3612099c2410132013401781d103aa02840e48d6b056e07540e480a102663a840178e4f025a0c3c7aa42f384ae0edc2fa85b2856f3d6c3b183b70d9e196c9b581f71e3104ce01781c5006e496c8da8f5b16ae13e43b183b70d9e1b2c364865b0e621d0c9b5808127723c647a681f71c9e345c099824d1aee3c84a0880bd016302c48ac42418132071412081d503920adc750925b16ae111c7aa42b788923d52120c09904820adc6b184491bd90ade0e2925b16ae111c6f64241813207140e582411aa6496c5ab84471ae909062248d74809b02640e2804d04820adc0e582f31a7e114c01a932516ad0ade1208099009a07146a78035264a2d5c22e84531ac5090604c804d038a478c0ea81c9006a4c945ab845d08a63a8204cc09903aa)) (q (ReplayFast.packedGroup 6 0x2cd2136c05f291104ee19c83c90e6d030e02f90f08043117c55d8aad058a2ba200dc18b00420b0c17082db066a006c26083eb023a189c1f79227093a4624061806b071e13fc09d80db01c21f243de80d88277030c0bf85e28187006c08e84c1093a0084313833505860b84315818b0302213c59280ef054249e40618501102e44da00dc01b09f60cd48da813a8037006c1f4801b01c6481c8ef413b87d2006e161801b02ae499c00d84cb0c42008431582c302ae09b409d818b2ada141a09dc2c3003618ac26582e1066a0f2a00dc33505860b84315834724f20f2c1a39279004256c41f78627023e0cd416182e10c56006c258813a803718841588437003504ee16186210c4e49e42e1833505c218aca538979075e4454811813b0ade0a1c1448a46868f0084ad883ef0c4e047c19a82c305c218ac310834708560ac400d843709620eba21bcafb043a232a1d7c8c90c4210ac2e194a712f2445423c856f15d90ac6310842b0b860ebc21b90e5021a284c15887b308f24384a878c5306ee30b221bc6210856170c4bc91090b56134c4a2821f18dd0ebe25890e4868f0b0c1708627066a0a8407891b1066a0b0c170862b07950cd619a924301de2aa44ff810909c2077c1b98020866b0b0c0ab862702a6038406d913b05c218ac17983350fba047c8ba89c8866b036c0c582c302ae0384179813f02a6008489d836f26a60f740f087c31be201ac23442c38586066c19a8346870f03fc1bdc82d03f90d1e0c592150a8d0cd6161819b033a008489d818b01c6036c22e90df254e0cd48e78d190216467c3e4816101de13c489784e104763cd42d183872bf6142219ac1df192a0dbc27081fd26a211a2161c0210c56062c31786270a960fbc270853b02be0a8406d80e108ba46d48d5874723ee13ec91a9098853b043c10a83a5076e10c4840426d853a170a0f8c20d023d012e8df85e28043062c01084e52b62012c1e18469026b062c554808701120f7409e854680970084025924313fe035e0778aa880af04d48f4404b80424a440c584e50c4e18ac317862101c6036c07085c30fbe0f4402b9147086e4eec06b810b05020604025913909f24d7206bd29100ae451c07180e10c4e188407880ff0f6e27dc73680d71b46272421f40d7a3a63fb46ce405781c2036c3ef83d101c6062c9e9867900ae1edc0c04021898213a401080d71b2904d64c2813481af062c01080e102ae035c89e87c903e22d5206bc1550316130406b826d01fe0cd41b0834721ea3e0c08f4135826a0d3c1a68dc4826b36e483c402184da035c0c584c100420bb431082c302aa055c09a80ff066a0d841a3822d21ea3e0c426413584da062c09a810a8587189c315924301de0424136818b09961304278802105da1884413828d0b86141c0ec8470851b4914921426d8c4e09b406b802105da130426584a30c42062c6c782c3220203c4146924306c20dec06d80e10f1a11e453d821311f90b0e1768d8f153a0dec23c8bdb11fa2b341618bd486f723245f0890517da0b0e1678189100109b601082ed0982132c251862117a623ec5e581890bd6189c13689cb1b1e126c565426d85da440440c40d78316132c26084f10946188406b82c30212490c13c80f1075e2f4414f858706f6141c2f28bf904da002a1d7c2c301ae062c26584c109e2008431085c30a0e26c45e98bc911f64bf456542c381ae00840c580db01c205540ab82c301fe0d843c685748587008417684cb0c42062c095913d0f9201641618bd108ce40c47239061076e2d7a161cd8f0b862a7480e40d7899618840c580d702aa05041618e4522962fe41a9862718be026408783ae8587035c0ab8021045e135c17782c289af122c0aa84c1031603fc1b090f5095f043c08f447187f64b249ba40d7826a490a010c6210996130426b862f01ae0fa40848279248603c4010813581de1384413402196ca2d9c5b88b6915fa008409a85cf0e0e2cbc3ae8bd129962dba06bc4d70c5e062c0aa80d7095e042c07784e1104e2d645b140d78982035c238833481af036c070818b01fe0d843ef878d0996055426b862f0982188406b86270c56122c2e18be511ca2d8c41a90ec81af43d41fd810f01ad135e31784d6866b062c07f80db01c205043c587df07ba0cd2278c84324ce55b2274c4712521135e27492910996135a274c4cb09ae1304238c0f30316490c06d80e10282297c23885012bcd135e3138b88827749e431085c3031618ac8cf84d7171e2e4409d8abb0b52409c89e89f689af134c23c8b9b157a2ddc5cb85a90962543a269c8c9175a2dfc5d484b10b5a543a03ec87100fa22da257c18b233d129613c8b5c89370b3c484448d87ba4f0a1ccca87073218ac5444399873218bc53644698746047a21fcb1515ad105e1db811e881f4ed401e949c8733087c453439386ca42ea1c0d2dd08265632107ca73041e283a1bfd19b001e16da1b1c0cf0b560732190c2c701a10c7e41681f485fb00449f842c383260cf46cf810b289203bc7fa835d068a40649978ffe8553085c10f89c6848306b418582571d5e35541ae8eb6835b092c12681cc83535574462411f823e0d8c16181ad06c6047c1548b81048206a41c98aff061a2cc45e28ab68553047c1b182a885870e645bf425b80220074179411f84b6187c1c981a9023e0e64862825b0c56) (ReplayFast.packedGroup 6 0x328a044c2c3008e117c67395dd0dfa1d54678916b19ae07ec181401f808e33a41618cf10a260c0c26d815502b2328c66b844b0bea095c0448ce7003e1bd2044c04705860c0c0ac8cd702aa328c6788257025607e465f82d7198e02240438145029e034c07d80c919c6008c1be804107ba1b7c65a8ce10da613b217fcc731966329c1a3839d0005011e18180d30586011c63f802b062a32b422182ff2ba620f468f86c5092218d48d18347078633e217fc33d068a0d7467c82ff1a550c5663f802b1a5a0b0c7918d1f08760c546628d0687d700ac0188c7285ff0f0c773833b07f2138c1ee404785860bfc64283eb0586145c22384c305fe31dc18180d309be31e466283c31ac2468c27f8f69008e178c61142ff888e0bfa261c4df09ba0d04240870b0e1e18d436584ca88870b0c6968cad1a0e00c42298314860705441818c8e8863114c17fc4dd05fd0de61ad8c70862b0ce436e948e8607054464c8151058613742238c7105ff50741ad93da81a70b0c069830305fe1e92181c44b0f1d0bfe0a8879901a60bfc16183031e461e4a181c4310f1d034e06987a2837b13740de852281a70bfc0a887990f2e0b0c3d0802b0a26034c18183150d8a1b4419c8c3b0f290c0e01a839d26761e52069c513025605540ac87a50e66095c069878e85ff0b0c3cb81510f321e7417f87a3076612e439286cb22c611743d242ff8586110c3c7415182a20b0c3cb878f0a261e8c01783b7088e0c54365870f088e1374240835b0f410ba605f943e837b2ffc3da8bfa82a30c0c20b852705d20b0c181851306f2136c26e8ce30a62339c17f85972bba1c1437f87030d121b4c2ae83f9078633842768cb502a24eec42a8c51197e4bfc2b0944709ea07fc28f8521037a076c67741518a4e338c2ae837905860c0c2988ce707f20f0c67083c505d2577438087230a7633ac37f86d309ba12540a884c30abe30fa0a8cce72bba1c04391853b19d613740a884c50ac6159660389b900f624ba2b1cce119ce577437f86d30abf4bfcade84ed196a1374893857f19de4cc463a415199ce577437f86d319c213b465a87030b2e0bfc28984dd17fe13644208c3f18964bfc2fa856b19ae13d40fb81510a3e081cad7455d85860c0c174853119ce577438087230a76138467545318a4e338c1748303058613742988ceb0be60ee425c87250e8a4e1c65f844d277618846018413181911362268bfe8a87137c6158413184514c62938ce306f2136c24884e107f22f741e18ce909a63382293c303074a047a226c4db09ba301c2098c0e85d30b0c22682e92bd233aa174c42b06060b0c29385430aba02fc1748ce30a624a4421142e98856137c2af83a505d21b4439f943f2382335a2aec54319d2112c6514543888e0edc01784e10856144c26f84db181e4afc68382e90dce196c372934b0be24dca293c45f005e111c68f83b72b9913c626e8c0689db137c26e88cc89370e941db8ce2889b0b0c221844d19d10cce26f84dd069e572a181ccf106f20b0c28b802f1a5a111c278849b1a6e343c1818cff06663214692835b2ba50c0e161844709ba0d049ed83028667137c26d852907863214199835b1786104c5df437989da33c4017837919fe34b419e82c3088e0c0c36286350a4d14ee1dc84b889db0b0c19e84df09ba14ec1b384ed19d231d4670803d063a1b5c36a870f0dc20ba4671850b089610c422192bf1946339c67592911085142e26e848089db14ec1b382c30a260cf426d802f0a160edc1d785630d961c942768cf919ea111c29184b907de33ec2488c0e89db0cf401783af0d921d0c36286350586144c2b183b70a16137c26e831d06360d1c00384ed18f231fc7748e7d0ede111c09585f11902148c1f78fa68a770b0c289833d09be136c26e853b19de00bc2858379076e0ebc2b18cfd0d8a1b2468586350e860c6c276876f1a6257cc248852307de303a29dc33d058614ec0178379075e13c4ac086c48a7731d4161833d03aa137467485d3090a1594389453187864afc86b95e28a4f0d1c642452389be136c26e8bf117e6104c5f743798a160cf416185170ac600bc26f84db06ce149c18183790d9634dc6858725076e12e41e185231a61149e16184df09b6111caf48d2d1a0e12441db83c317e50de616185170ac600bc26f84db06060de43658d2d1a0e1c941db84b9078634a4291c49117e5142e19e82c3005e574c69283af0d8a18d42858cf706ce348c2788d1e8a170d1c63e44f1888e0de2274ccbf06fa338a26bcce909a70d3c63a44cba80a0c721bcc4dd06f1126e1cf95c50dba4f8a23fc3b51a520d0467d44718eb631c2233c36519d1117eae88ce6887f45ec9a7437986b211fc181420f8fda083a161c2c31a750cd6ae080b50c750b0e6438791066a10fc6888cf306f20b0c65083b70d5a028469c877b06ce469465e42c3887e34441618cf2887f33cc1bc83390da21b142b48c8686f30de46794437804e10821bcc379190d0fae1ce811e866b340419a8c87068a33ca19ac335190d0f2601783ae866b137c26e803d063a1b5437083c9194233cc19c83351a210f2626f84dd007a0c7431a86c5004e33cc1d7c51527550de61ad8d2e868f137c26e803d068a0c7219cc39d06f10cd664382c3823e0ecc69a80350a2a019c0458791025605540e680fb1a4e287c69742b18bda))) (q (q (ReplayFast.packedGroup 6 0xb7e00f91410b3e0b5c9f3809904660b7caa48424862b00b402983b7076a34ca16fc4db09ba4c3421083c307de10c2119c01f09be136c26e845b08b24c348b08c5118520fbc5ea4099803e4f9c8a082d7005a014c19e8315046611648b08385013211fa119c411003e00b416b83150b3e08cc00782df2562007c28c8d3706ba321216fc33d0b3e4cd44079129199508ce9f3859f280608cc16f8bd10b850a5e9f3859f052e4502208c01f005a0b5c18a833d00a60edc20842978a3a496c01b950302ea4ba414b8195261110c697f8c508843137c26d84dd22c230a2208c01f27ce45041c284590743167c8a0842501fa0e841e184728743437c1fc438589be136c9868c0517e60de61e192fe862b0cf42cf914108b6318418a805722c2026218ac5e126690b5e029802d082e1e5a0a1c4db181e26ec03d8936805b0de4016814318ea007c28e833d08ce33bc3fa82d719c20d3c67442d78a520b5a0a1c7a3005a0cf420084e10f4504b626d84dd136e301403d892c820f006c200402d99e2014c0838ca308221e8c0a1812d062a0e841f8842119d200b426d8385098a133c633856f18c50e160298107194610443d18143025a0c541d083f1084200b424d84db070a310c62384c721b50e160298107194610443d18143025a0c54210802d003e10c421984d119ce182c33c929a805b04ac01684db181e13145ff843319ce0e142488ce28843050c20883a1064a1e8c18a8053020e04b46518ceb284633a4237844519e20ee422643a1862a014c08387a30822050c0968ca309be2fd426f84db185e33c41dc849b19d612442628ce7184610cc674431580a6041c3d18411028604b426f84db0f6a0fd43108cf1084230c45f9856f186504b665184df09b60e843da83f5025a267c5f9812f19d612f45f780cf062904b626f84db025a26a44d68cf1077215bc67584bf135d04b600f84df025e04b403d8ceb19ae247430586f312410e8600f84df09b60e8461789ab025e04b46758cd70c16136467484132b92339a1d0c11f07e2007c1d089bd19e20ee42b78ceb0c0a26fa1d0c3f1003e04bc096807b19d6335c49d860b0de624fa0a1c4110f46014c26e81430aca058e26f84dd07de269c5f8807b122d050e20887a309be136c26e814302c60fbc2608c2882c7136c26e8c511856131c1f88c0718ba1bcc62c414388221e8c0838ceb0742058c26f84dd07de063c5f8814302b91086260811d031e0572208c1071946014c208843f19d604bc2108992887f10440838ca300a610fc674844308962ec46518993019e2b22225c4db089601ec4cb84311329112e26d88ff086223ea221c4db097a265c5da807b11fd10fe208805313322edc03d89008823041c651805309b6104400d8bdd176e13145e68ce9086310cc6738491093633c2208cceb020e014c26d8411031e057408e8bb508430ee46784411820e136c1f38bdc8743128c26d84dd18a230ac08e83f102ba3164497818d043e2e521c2d5c522ba4d2a181c4450665041e3d180530606041c1bccceb06f2014a083c05318ea041c671802709be1084678410787864d4400f845b1b7e07f430594bd05d2055c314810686f333c41dc811e862b137c26d8ae115be22f456a807b12d6130467883b919d50c0e6708c75003e009c01e80470db6193c050815100a10b0e9a780471905014e0298c8e80b3139c1c2870a80a732640298c9b08821374161884b0e261c3c32786cb00b211c464e405999320164644801f25161f746388c8b10a63232161c3791931014e64c83791932136c26e8053193a1444161870b0e1e1b4437e86cb0606325c2178313000a102a181c0591912007c2ce95e319260ce464f42c380a632741618c91003e0164644845b19321e6426f84dd0902121421785d10bb2325c646936f0b3a4c9c23581012bc6124c2e18c93193e060425f839d078e2fd2029c2c3192232643cc801f09ba14641b3852900a61c4c24285d10b221542029c2c3192214a43cc8367003e1464638805305af17842ab40538056193c0e280530076076c64542c398e232641a080591912007c01583470db6193c9b68151838a496a05bc59b016e104207dc3590a220c4a069c51106b24f6c1894059991e01642248c9880b30164638409f887e503202ccc8f09ba32641ad84810e1e1b2c8dc8515193d011e26f84dd2679007e161801f008e5794023801f2bd20b0a023c09f003e034c015805908ba007c069809f00560b0c023843105860b5c6944047858632bc0238cb281a7007c0a882c309b6323c6788ceb0be603ec671806701a61c8418140d382a2323c1618cf1003e33ac07d8ce300ce17cc26d80d3060712ec095955081a7054464787270eb21174161863501a633c400f8ceb01f6338c2f9809f09be328c1818ce10786118c6118621184d0c0e26f84dd007a4ed418e832319de0cf428f84ef0ee24fd412a85d11aba333a04fc09f18e903ee1d095be813f007c16195e9003e3204161809f0062011c642409f81f6027a16bc0471a5903ee22e8c72813f054463840478a2e011a044c3b3023d0166161851702a2327c64d80478766404c25c401f8586011c67480fb1946112c044801f19e20c0c01a81f903f6022c65f8cd700b2019c03286710dce331c344809e80cb019c03284e881f7022479183028113011c181808908ba) (ReplayFast.packedGroup 6 0x2641f58009062e015c16186350d8a02bc2888313005a014c65640af801202ba05bc09907d6002418b8057058618d4362801f085611541898511015f34ac6588c83060634c2053c01f0b3a116421283172521016604c84df09ba0d04224848100b2130a04ccc75000e33a40048cef069a4d3c36a86e100ca02648c08ca30db6193c01e81d502610266674801f000a339c2ce831719d631d41818ca308b24a442124009801234b46428cf1011232cc2248332811311740034047800e329c2138cae80130264023842b001233a41998c7480131454044842b0012001400f80a707d60c4c3628635068e31f422a8c80814f007c22d84591a4102660048005003e1e8c3c787930f421454001859d068e1e5431a86c50ea246e41d987a52bc61e72023c01f0a3200140238ce70b3a17842e24047808e00240028003013231f463f80fb08820ecc0de40998012000c28a8005000e0d1c31a86c50ea20ecc04c80ae808f0014003801f023e011c1ce83b30a2a03ec1a386350d8a02dc68f8d212372029c65540b7800a03ec04cc02b00120d1c31a86c506261b6c3278099003e01e48dc809f195e32e43ed8853016d03ee0038c7d1902109c63c4099868e18d43628005000e0264057cd1f1a0a34848dc8cc5195502661a386350d8a001c03c91b9013e342465780670131027e0048007003e109c17f815514fd01e60038d29084e341a023c009003e1464002800709ba339c6748c75007a011c36d86d70daa193c38786e100ca01e404c8ca30fa2071424285d12445026605f87bb230901e60048c75008e1b6c327803d000a339c03c8cb518ea007c0e387db03921f44651407988020fec31792c91005002626b8345068231fa001c4df09ba14541ce833900061b4418e86c522850016004800519d100260028007003e002421684331946029c6754009800a137400486ff0e1a134c2404009800a137c26d84dd0816102400484ef06461b5c38784d30a15001626f84db09ba02642178341013e102c204800500f1027e26f84dd0dfe1c0c36986cb06360c7427394048133001c00f8099087a10d465680a71a51026604f86c50c6a026204fc4db09ba027c2058409000a13ac189834518fd027e37f86d301330d1c63f4079801213ac2ef831c800f001c16b84e1015d014e2278d28805b11242208cae800f00b4003814300a500b608f8079000e0b5c0168053073e0edc03d809901f60fc409689008133014c03c807b005a0edc04f800701320b5c26e80fb125e100419282331966124449992f3124901e6003887b00a600b400389a1076e137c4d587a909ba26e404f809905ae00bc17c807902c610041198325092232cc6928cff12660cd401e8c8482c7014c01683b7073e001c26f89ab05ae0fc40968998825f01ec08f40fb89be26ac5fa807b1235027e07d8007062a027c4d040fb80a6105c016409f8132014c659812f1a65001e04c84db000e0c541f38c0e800f03ec0038163098a047c04c82d7005a014c1cf83b71a1e32cc1e1849119fe24cc04f8bcc82c70b5c016805309b6303c5ee839f076e04b668783c319fe027e1a08d2c800f02640168053003e136c0038c0f076e08cc65993bb1986027c26792eb0c16310c5ad8cdf126611241528cc8813f57dc26d84dd18a2007c26884552759001e0038233023d001e26384c501f60b5c1f8833d094604ac04c8053005a00bc26f84dd0786124404f8515076e0ebc36286351dd2001c18e8ca52b8633da04fc099005a007c2d283270c32184c6598cff1266027c6238c4b0b1e1d342fd40fb813200b402984df09b630bc07d8bf5076e0e1424884c5184624cc65940fb89b6137c6178099005a014c5fa839f05be329c2628c230892341a04cc02d00a602640b1801f02f616741bc8425060e04b404c8bff0662474407d849f294237dc0be84df17ea007c1e88325176e18743038c1708fa336a07dc12d060e026419891d116960de45ff80cd003e1694309816f02d2306407d801f02f616741bc8425017e04b426f8bf5060e04741d04331803e05ec2ce8379084a02fc09684df17ea0c1c249833109b20e8659280e10fbd0cc6302801e82f70c1c096809909e212840bd84df17ea11bc1988037024903ee07d89a086f30c1c04c8379003d0c1e26d812d013208cc607412d8132007c096830706f3116c22c8498860f437c00f412d8036014c00f932723be04b216fc02d00a60e7c1da8d08846700b40298163873e0edc6874105803645fa05bccd10882334a04cc099015f0c5408f409985ae138400f8c6108b600b402984dd07420b5c04c83c3003e31849d640998132007c22d8c61016e4eb405740b785ae138416b802d00a6137c1fc8bf506ce0edc05b40fb859652a205bc053005a00bc6928ccd1a5a34dc05b842f236e03ea057c2d7005a014c26f84db09ba30a46158c2117e2130418381631781026616b802d00a6007c26e91410b3e4f9c04c823305be3184057801106f204141e183ef25fe0e866038c3f076e34942178d2c820b0cec1c7915109f2041415d4379803e318426f84dd06f245845e04379803e318426d84dd078a0f0c97f8bd517ae1254271884e85bf0b5c00f914127ce026426d84dd05be0e84986842106f22f521d0c01f22824f9c11983a085bf007c16b914127ce026411990df05be0e1618a84df17e9)) (q (ReplayFast.packedGroup 6 0x42e20e1c7f5038504a60078128875f181ca0542e988ae0ba20d3c51b034d0ea600c83ce829311640a443a7805634f21d0c33d104d0e7e57a8a1c84174bbc8a2820a82ef05dc0bf8e5a870f290c3178a130c56290a1c2c62f0c5a10021c0cc6911490df6502859286f30f0c27083f886cb15bc981436191721f3447243599b8230e46e4435786ae0d6213fc27f2a7e54ec464427f94b2293c13f8a7686b32c14561827f17510d5e3f587e68697061c0c4886c868f221c4fa821f1401063e0c78fec868b483c02b4341a6a6018219cc1eb10050cd6a778e3e866714fc2a243318c4a42da193c7df004647b41e6432589ee14044bb4323a28a430498c431d874e047a11fc38b047e0e320dec01b1a8d039607287c101ba06f218dcb0d04da09de1b2810e837f14040df8276862b15bc2d4831b0eca163c3078314863716a430a86110ebe2d0a18ac74d0bf90c1e8e9925886070c0ca0e4149817e16740a443038d9e193c42943018a3614a410742ff81e2512a17cc90517d2087c5b742df87e6262a16bc5c3294e0732161c62707b50ad608f8ad3298d0a9609a836e831f27b419e932f1441056e8d0818f0b6a468c0ad4297897a0e02140c4ff09f2083a069c0d3217d09d63138af284e7001c26842719b6628f2119ca45096228c2107c5570fea15420e0c39108d106f64168c36836b05ec01b810882f71fd48cd417382f239da0b7c0a10ef505a61d4811e82c7075420341558bde09ca0a8cedb023d034e06983571ba505368b382708297083c4328892829300dca81800701cd04f6074811e826b04d456983f507e218940fc81fb006a022c03182bb00ce04f430f81438c5a0bda09ec11f01d2187c26c84d519da128420c91cc8263076498c412d825a0d6c1ac8df8825b42bc1b28dc6820b200c082847b2a5504165ca892f04262a2a07dc22b0615035e6c689631eb102be76e80af06b60d3c76a40d3a12a41f41a58dc8816f21ecaa7893e815f35641a08d5a814f2e84aa5407983d64d0a00bc00f002e1f22001c00302e501a6001872e800f029c002c2e3000a001c92d840c800f029c034819b05c6001430e860500f202bc3db82811cc210340f081b52546117400340a7800a181400280a70a3a07649ae95ed0c35029e30f86230c42029ca9440afa26a117461e40a785c6081410481f9226901e604390d108d1001e07080db01c601a4171800503fa496c14b8e6b000e0bcc0fa400783fa062c00b838703da48b4a674005800e0014171819b0c4601e415a904880f30b8c30f862300f2565c9ba93430c3a448c2d5860d023e07f4a098214813f242c8414079831601e400382e303364aac17940999ca6047a03cc007033601e4044c0db05e501e600380050336412493d800585c601e4002918e80f30b8c306807901ae2e0a03cc17f000a490a00fc78305010016171860d02820534002803700d207f431180db01fe007c032ca4d00c3015c1b7880280b30ff463d4053829637c2023d1270381001e30f8623000e043400fc0e101b61e34171827501de1722003c18b05c618346fd8c5b213e0d82002c1530601000e00380030a52007c28c80050f1e0d9c02980470fea155a029c005003e1e3c00180070012011e00385e1003d000e002800319f1001e0038089021100b60f08e5913a5001e0028c7f000e007c0fc8035280e00140238d2b196e33040168d2c808f0014674402d8a220d742c48d40800b001c00f84dd000a00b40188449008e014c02c8c8306b600d4a03800b090232ec389803b26c501660298007003e00d40ef932480a739c40024047800a00b4224803109ba034a016c00319c231d40168cef0a52011c00280cd003e04242f28d5c80870644924402d800a011c3d180cd000e007c1b2803503f61474021802d1ace338a023c01f0a3a0cf400287a32b92339c0668007008601940168ce30786468c2488ceb088a150c01a81fb0b6a022a021c01f000a5724673859d09ba1b8c3878481090a10ac021402d86fa00b465f40438ba21712016c1f9000d0016002808919450016003801f000a16740168459084a010c0c98047000e00cc00f8459017e0414011404780c2018c39b4043800e007c22c80bf0086011c0a4911c8087001c00f80bf264e00cc00180610fbe008c2a180430882460467d4047800e00cc0238063027a022a023c01f08b2167439b8424805b1e94002801f18e60d6c659802d0946115402c8046805b1e94029807919660fbc002802d195e0ecc291407980a632cc0018ca52bee1e9400284df00f230ac2a184130882011c1ce8bf480f3000c65287a509ba0f0c1928ca7073a301a029cc7306b61e94002801f09b6014c03c8bdd08262f3401683e914fd01e6639835b00a61e9400284df09b601e45e18413177e13840164079800632943d283c3194e32cc02cc5690dba0ce2029c003194a1e9426f84dd17820f0c6538bb3073a32ca002c08919560fac639835b0009002628c8529271d001626e842f0902136c26e870b0e1e1bf4365840909d60c4a001c01f09ba001400480990006347c63e8d2300b20fdc0a88caa8007002418b8057058618d43628099000e007c001878f0f3e1e8402c875b0f4a110405f88330f39000e004831700ae026405380b700a6128c04f805900f2000c696409f814e02dc0298009013232c4288809e80a7) (q (ReplayFast.packedGroup 6 0x1ec5088a4905a24ca47244271912a28945088a4905a204ac089810d251219a435487150d4e28b404d92b324de078c940424782564e3451289e7112a01ec3178a1105a2061431383870b52084c41189cf140250cc0f58c37210a091a137c11b1449091e16c926f0219029e79280a725ed08de8968a650426238a0f9c037002e500a0e1d3190385036631580c581461fd44a18955140a004400980c503fa15243fa862d0542036411b833303e6426211bc505046e07d2062c6251286004c3fa8a05014625543ee861f186a357429485910c5a0a8406c909903fa031494d904715660ce2051c591014508c600b91848147028c312861f0fea18b411892830fba0df403681fd03c60a3417b897f24fe24ac49480b711be3394583887684634a0c31287f5186a08c4312852b1ab908c63fa89431cca27f2051c61f0a3218943fa881d0c3e1f949028e850c4a1fd42c1833d0c5a16440528943239a28142e1807f001e009421594bb23623cd417b83bd12fe26cc051902d1c8636ac28a82310ee9028e37b83ed1c7a369405186fa848b234c5498217164d08d60c092f914d108ce122800f20ad06366a292192321058625a8af682bb40bc1c04147830a01ec1b2411d9e820e5c8268395206d046e0a38007028e046c00d82328237046c31781470236128c138811d031a005c30b4153802e0a3208dc153028e09c408d8a0f1126189410989cd286a27c442c92e11f4a1cb208dc11b141d054e00d8147828e25440a9862f10d2253c315821f12a5054e0a38951096e22643178a150c56087c524411b8236224a0a3c6210c46283c449861f0237087c5204117843e253a08ac27901f7005c20640df8ac24d1c081873e80ab09a40054039802e062c06f8038808f005c9214039802e062c00d815f057e00e45c58047158203ec38f86b1022a2f4459b8117173a0f9c25184c7174e16b402a4117a3164b4c114925d1605045602380171042006c5d280fb0e2a1db4560815f057e128c08a8ba723ea17b4170411585c6057a07dc01b02a6006c560804700722e2c00b818b0b5a03ec251811717a22cdc08a8b9d00ab015408d88490072006c5bd8bd117162b042d6804702be0afc00b818b172a505c59b8ac116064d0411594e91c3e1a8400691768237006c560801706322c0c13e8787141d015600d8b7b17a22b0400b818b039a046c123830b282e462411d8451047a00742828055071e08d441541158ed204545ca840323bd046e00b801b17a22cdc560804700722e2c18c8b0304560c2c0b28bae822f006c560804702be005c0c58ba505b6058459b40fb83ba011e00d80391716057c15f801703162b040038ba70b5a011c0ae83e7022e046c5ce84a705622cdc0a380fb05322e94a5c87730d6a0454201843881f703ec5604147974e09e42e1829904de2c0a023c01b000e00e40af818b028e0c7c2e18bf92b3a0a6414f8a0f008e002a137cb9d18d609ba18fc01b1582001c5d3815f063e0a7c14a8ba516062f14170431f802e472400d803917162b040038ba70b5a005c58182a117a22cdc115830b02ca141a07dcb0329da03ea01cc00700710b8616d8b368073006c5d3872d173a072c13c815f002e062c16d8b3715820b845d2941700722c0a170c01b02be0b6c59b8ac1002e2f148e48b02858b005c4ff42858316005c9244039807249245ca426fa3be00e45ca41dd802e20820e5c017021105865e291bb1605057e00b918e82a7001c5d34141802e057a09fc4b7290e0b4495040b1964202c2071c01713110386a9a81ca81b7255c1ac40b19a9a370c6fa40898bb20e1a032c2e100a501860308f9f04ae0c2a030c24b115d014e00b8d8a803f0fe418e4017803e005c06d80e301c2006c0c591ab033e117492d84f709f201845ae806500a603c42bd80f30bd2002c31e82850569019608f801f002e413c030806504de2d7492d845d235627242f4828480cb01840708017033e13dc06d818b0af61ef40c081190f91018608f818b01c2036c00f845d002e067c27c80ff00a60e8c89c80b080a7055c3c581fd0f1a0c7a00fc01701b603840c5811b05b643145dc80ff003e46ac22e8064803f038408d8bb905b6005c0c582930572360c76b401780c20504070818b01b6007c07f805301c64ccc00b829b0f161e34032c06503f901c61a9880280c3014c0c5845d02c207f408e93bb08d1014e06d80e1003e014c3c6813f0536005c0c5807100d61f0c1ee806080e3055c0a98468803f2d7400f80e10111007e00f8bd1002e038c0c584fd064a4f9c92e807103c1072e56182c5156101c68e795ae80d31d2c034401f80e2005c0c5919f06de007a083caa5161209ec1448b2c80e3005c88081e101b603841799352803f007c071801b08ee440454e82b4803f005c0c581e1067a467c1a240178396041c06d80e10036062c00b87df003e1f240ee92b300e21f520eec7f52a51007e08380ff03ba007a00bc7f500360ff4083818b177a005c8cf8f34803f036c07087df003d041e06d837b010e0f340c580e1079e1f7c246878d020e1f24245829b10050dee070818b076a0f3c1f5818b02fe0dea1e7c3eb020e0f34070915903161f249888017079e213c401857f05590fae0a98157020e0c721e7c7372296122a083c7f5020d0f3608c80e103160ed64a187c882c702840b1435186a2) (ReplayFast.packedGroup 6 0xbc40f5826b0d7608147378bd684d749bc0f5817d02fe3c0456242218c5a0882111c8cf120a22e446d8bc5120d08863178fcb0c5208845f18901042e29f2110c62305b20a4459e419f89f2067a0e9c5010a564f7209ec4d5232a04f20d2c38b071a13e48154175867a0de402b402b80560c4a0aece5726a501c68618bac80df4d241c5806f0939016e720815c80a353cc81e40438cfa0a74881403f82ea0ae2013c03f00a201c40e980270c4a18ac0da861f0c5a028c062806d0fba07ec01ec28d09b20c72013c1d300e2152c849807100a200fc01392b30bc207dc30e8629212a06948164027807e00f40e9805100b620140138037100e0ab403b832b0a81009e0388dbd007e042401380432551016e0e9803d065a012402d41d3807a01c401f85290a361554312820e810300dc4854071807e01c40ef8ff080e300fc13c81db007a00fc028852925920ab403b9437033614240cb87cb00b60cac7808f7d03f207dc85e809880b7014403b82ad007a00fc294878103f20542028c03f1b7a01447f881df004e0132028c03d007e146c294827900a24c640e388630aa5014601f8dbd03a2424c0ed8f3f00760144040902d03f607dc72a91ad1ee602844468c5680a300fc0ed8f3f0fea36f49a18fcb03f607dc72a8f7301423c9a01fc5930b1a014401f909100b601c404c81d9258101c601f803d2122014472a822100e20cf4780805b03ee074a110d0910a1a424a038c05b038a07fc03881d303ee424c7b983250445074e7f8902d05de0204135405183f2424401e803f0b1a016c02890930a1a07fc780833d00e307646de86771e7d014601f858d1fe207ec0fc902d05ea0bbc0408ac2807f16340288071007d02ce11081030d1501c602e8dbd014239540fd8fca80bb18bc49d403f80a2163484990912686017481681fb03ee39547b9803f1fe236f405088f30512448c9018070807f07646de803f1e7d017602893432122424c286858d01023fc40ec8dbd1e7e017476c8029016607e47b981030ac2080439f8a75059e15ca059cdbd2122424c286858d1caa02841a9898080bb36f42c6909108ba017472a91ad212a02841a989ea8103094c128909500ba3b62028c03d2632002c2c680e4807b014401e90910b26163402dc0e503aa36f201ec03d00a2016c08688630c46225c92688b1138a16a484a405b807a41cc846862d1b7a0d3c1b5880280a301440ef805b0c5e36f41b5848b15a63954050890080b700f41b5867480a342446de81c520e6424c27983511caa1cec22e864d06723b6201ec1ff03a6424c01e81df03b24244a0c858d1b7a3cfc2868676807b36f401e90910b26014201ed073007a074c17d919b140a1f74062800f004a395476c90950142009c441878503923cfc119857f1f520d1405986970c7e196402d8f7303ee434c3fd8080804f031484a87dd1db2281472a9093049e095c7d4902d046607dc0138f7283a73fc417181d31caa36f40e880a11b3650641b6888a83a73fc40fc81fb006a117481682f51db20bbc12889d903a6466c84842e3a5de07fc83981c506aa076c79f80771b7a00ec9e4867f0cf61934342835903f2466417143599caa46b49be43559fe241cc1aa835903f207ec022858d257a0bd43c3835686b3395484890731b7a13cc8494355a122071422e805d1caa175484a850f1b7a46b40508538868b097c13488391f510ce68398dbd007a122c3e84325814236f2028c58d03aa039201fc0a11775009e79f803b0ac2016c0f180270142072401f8c57040241cc34388811e02193419e8050863f1a04349944710723d8a18cc2f7032e258211bc23714c22b7411b8b3884cf266c439821f130507960f5947c835b1fc40d6830b04ae3aba0dfc02b0a2a4dfa062c5e503be1f74133804b03ca0c640df91cd0c1603120dfc1e503be179413382a101e24c9418c854d0fba499c00781bf2812036218cc1e50bca1f7428c861f12e907963ee81df24ce1794133851916a20792133c1df0bca18b4311924c82e31244864801d071903ae22a8426811b064c1aa4003811a0f2c0018b8d011b18bc623400380060e6410989268007000c0428b1f04f62b9a001c2ed124e0c7c6208325189a172c18c86bb0d46311c001808d02e20e62001c3190d761a8c35f831f18820b9c4938267136a061489d8b1f01d64b1c00182290222044c5a98c4528fa0cce0fb8938864b099c6238193053e1e1c68c8b78863f0c7c3138c46863f0c7c0c98c46863f311c18f8621189d0c7e5738267136a0b442f89249019a313418c86bb0d364fcc12e431984ce26d4a6b8ae684cf006c6234171924e05c40478319184a2c7c4fb8266827f01ec09f4319811a023c1cc91f318490b8e83f8e7f1e7d0b8630382e485af17c416b42b185ba4812152c2dd05710a66109839884fb0b6c029413b87ba04ea138c17d250d09be1528372848f1474af640e581ca254c00d8a4081cb091c51d826f070e172c0728a3308f222540c289e70b5629043178a11059a0a249ce426f8c4e2902123c0e5146629040c9862f1422091c52482d1233e09e4a4389e70d76033c2d6869b04b9091e3108a4082e705cc93740e5948209bc00d862112a618bc1388a3f097a29243178271147e091c5128297021a09f4093930d03d6464c15e841b0326189c17f9307239a0394214427d912a))))) (q (q (q (ReplayFast.packedGroup 6 0x26620b9034806340d4018905320d605a481a4031823e41ac1d9805f0a2a4194033918101a201d4018906d01d6416401a808b0256026419e85be8133359c66e80768063392c08f906b03f23dc422e80d108a600d42d2805f0766019c832808b029e4a3c018825500c23f9c11992c11e6e08041cc84c5072243d42828e5a8063019c045812b01a2114c28b803107860f145c180f519ba20dc4188f9f016a090c82c40318256034401891a302b6122424883f920b20cf4131404f87aa0fe4012c593008a0092026c62b014500961be812102de013404c8583001e02943ee8943004e00941db807701b207dc02785e70601013e01380d3067e013c7bd416f8242003c19e817b12aa02944a18025004e160c1db82b30ac203640fb8f1702de36020bdc04d0243048408881b4824318940ff80990fea160c007833d02f6009401b8027036a029406c807f076e0acc1e481f704be158436282051d523e14119831e813303140da404d8fea0dfa009c36b00ed003e007949b04cd003e009800f037e077c04c92c10099004e090800f1c2239540df87dd1c06031474184531a92250c00981df04ae093c7218e2102ca08ec16c81c90542189c2308a30824306fc6a4800f1c2200ec0628e830fba380c72a825f0242095c72181f71c32072410081a30cfe1b34a0e8e7a8243003c7088e55037e1f7470180c51d06114c6a4812103be03140e492a9009a27840368110801f39540df87dd1c06031474184531286003c119857f1c42097c2cc824f0cc906fe0848e311cf6352472a835b04d63a0c94581491c2239e4429842f037e3a02135cd491caa0c0c4038e1084670764119426786e601da131c43d016a3004418423d86920e4c6e5834d1bbd08c61b780768447019c1184221a8320da403b4187888e121a0b9c017020238fa060c037013d01de03b862d018105462b083a6818301dc31580c08223189406c8d5d03ee0b52060c07704d6240450e821916d501de060811116d605cc0888151153a01dc0608803056a061ca248b88830f497c1824077822205cc17c80c102a22bf479e8803156a01dc5b88bc5061a2cba0b9c1110182189c5b5415182223cf4042880282230884088862f14390446088821d0c5e2402088c0c116da18bc5f140c185da3cf42ba8ab5018204440c3815103d63c0495e88cf06c21eac48382cf26461aec35f86a30cda2f4414f81732522099c5e788fd0ab64b1c47f81a1845207920a8c111030e0bb455a8f3d0aea236c16081511e024af4467836105e21aec35194e9252223f20a8c11111b60bb40f18291119e0d840a88187830e240400d887282a30bb455a822b058204440d082f1120e1adc00386a91826099a088c0c105da2ad479e85750312087c11e822302a204440f1808505da3cf458881a105622faa0d0c22b04f60b04155932282230bb455a822302a2087c0c48f3d0aea3c0495992bd178e2c44047827b0222266c0038beb263e0bba088cb110456044417540c185da15d479e80850342087c0c482ed156a0be41448f3d038a15d40ff8b1104c60544160822b178a0bc45f586bb0d6e001c03b86a30d52099c98b94e918260304a3a81e31e023e42131c1a10447087c1768ab50aea0a743d582cf17d506861768ab505f20a242ba82230f56241c16781a104c6079413388ff030e535c08985eb0f3604da0d0c2ed0aea3cf4111830d05da0be41488ab50aea0a2411187ab120e4ad40d0890305c6270416d826705f71fbc08f42e3860e167c794944b24220ffa111c2ed0522068479e8223056301dc084429185da3cf4042857483430bb417c8037019a15d455a8a9d0522087c46782b1045202f4967878d03d6431410182670342535c98e956a8563233c1768a9d156a15d41588873000e098c11142b185da0be42ba818729ae1aec34d82e311b6079415888ff2ab6241a171c2cd09990a461768a9d156a03342ba8903162206241718291053a0bc40a886bb04561a6c12c42e3806e15d405e92cf0f1a49ba11ec03705da3cf42ba823d017a0bca11ec2ed1e7a15d411e81ab0ef108f617689030aea2ad4148829d02a22c44115823c85230afc1609205168908f61768f3d053e0bb455a8b1104f63e3411e8017133508f61768903053a04ac30e82e4818308a410f956f16220bb417c8575156a059416694d7053a1aec0a8823d04761a8c08894e90a020064060829117b20cdc23a429d85da3cf410f81890aea07ac78092bd16220a745ef81e5156a0594114827b05e21aec35192c708da2f6214ec2ed05c6099c14e8f3d043e06242ba811305f6481416e8ab517d617ac3cd8bcf053e05ca17dc2ed05c6099c089821f1e7a15d40f592bd16224ad45e3808f1e0206241148ab504f60bae17582efa5222f62171d0c50ae90a7610f8ad105da0be42ba81eb1e023cf410f828929ae1aec35c86a30e964af4588829d0f562faa14ec2890b5217fc5ef81e50452340c9638bd885234b2495981a103c65374ab54077853e01da0a8cb2f043e2d1203bc007044209ac40182910336076415680772592022c1fd81508523047c135822110060a74003819b05224e3417942918522272214ec08515390a46ac98e2f07f610041bc84bf201509ae11088030fea164c315826b23e60fe2135c22110061894315861f153a2dac4808b0f167a2b3c5f382cf0312) (ReplayFast.packedGroup 6 0xd5c2b78106812751240c9810b01de0e8403b401181e20fbc1d4819316c2178c008809503cd020614b87b5024e064c00d90f70e6e057c04980970102079203cc231158208b403c8abb007225941128ac3116e23243108479158e170c55e94a7156e023403d856f1d3908c63138ac0845b2b0403c8abb044a2b0c3138621158e170ca538891221d01e6118822d077a089403c84bd158108c645b803912ca08b41de822515862adc03c807b1582188456384b7042e15bc0a38a4f1d2e2a9c0fd9432845b2ae4560822526864ad45538ab7007225941128ac3116e051c11642258c562b0203ccab7116e2b0c55f8ab91e921bb438b874b044a08c456386af0db22a9c15f807903f908c63108ac0844b22dc55f8ac3156e2ae47a48ac10dda1ba41bb83e500ea0894116c621158d08962b784ab077506b60339264831b07ec0cd912f011505e600b8dfa82d31e1c04f415f82f20cd20acd007118904a621582d6811b006c0464019803204a20a5c0172535051604f8a12826f0b4409b41338596208a07bc0f70265020e15f8082827704ec40f4141802e22a204dc33d0282026c0a2809f0ab105160ef814182820a54095833d0136001c00d801707d236540b78a4b08022aac0a5414182a604ae14f809e81db1ee4013835d031902d6202822504ae55ca04dc0170c5a189414680770fea050407684c50c4a026c0ac801b002e0fa423b8045016a047a076c01b028209cca5a80ed00ee006c027812b0fea1ca4312814101360564316801b02ea047c082810e825718940b440ed8c4a005c31680450519026e31281410316026c0af814507ba04ac0768fa48257026c0af801b009e05045c183c701b2164a08cc241035a00c41ae8008813718b404d82a10fea04aa04dc01b009e050400b818b01364a6c97d8c5b023209c41e8861f276e4d2496690d481370a54078801b009e05045c1809b00b90506116814084272a4c10988d2845b005c0c581fb2a4d084626c845b00d907be91b810901da4de2097c279010a00940f788d706ae087c084845d002e003c097897283df04240a491df2406292c00941c984ee2c320dcc3f303920b7a04ed01f013a444c2eb910482f7477c907414b87b605ea086d2b7040a4fe417a40e180ba4acc04f80770ab23c04a4c40ada4b6012a02ec05d0c5a052a02ec0ad01c204340dc821100b906e631788aa81c30434317901a807b0fc401e40ad81c2052c05640e18c5a02b6086862f2741027e31288630372027c05681f701c21f746af915b008d038605681f72566068c780833106e502b60dc80ad040e005c93340ad8c4a027c31481b9015a001c872822d01c200bc3ee8a05128649fc0fe8011079607bc60581f0845b43140dc40ad813e031431286290372001c872925b048e14740d180ad01c208b40fb83e91edd08b601781fc81c34aa407082c9059e0d1c10e88d8815b07ac16d80ac837318740dc8629013e0b940fb926f040a05f4119903c8373027c2f3822d03fa07ac3128629037108b60fc8035271a30da0dcc61d037108861eb88e8822f045c07241b99bba0b94017409f813e4acc964822d0c3a08840f781b924ba0cbc7f942219b36027c96491450345027e3138d190c4a08841ff8d9b04120dbc8a28049013e0422110cd9b0442346457582088443366c110422d9b3617a2017c1c3005d083610688ed043624c2106c219043a2e5a08bc11710d1052e315814a805f03940fc81f713a200c42c490371c9a00bc0048e8b0142101c106935122a241041de840e838700240ea80308237046c50340bd9f9654a2026c1df0fea54a42a78d19034e080a01ec61f0b2601340e3803d018a01b2026c5930a7e18b402280bd075214942bd809b24de042402382e5009900f62c9862d008a18ac05e8625038e250c01a803c817b02f40da8592817b18941d480ff0202011401b832703ce02f404d89fd0386164a0f3c0b9064d027e01b85c9003a027a0c6c18d075646420f1d13707ba0dba0e4c18910f501060209342837f0d4c03b41a380ae08c20ccc96912822e8a0bdc371047a01da0b7c23711aa4d0c8918bc5113905a600b862d0519056e1f183e1118d053e95983fd0442480cad6412b80ae01da081c06d09b1004e245801281eb54bc53a40eb875e40f206fd301093d01060539375046e033c19040099b4a04ac6da811f001236a41ce8da48013002401a806701f6022a004c00903f235fa004c0411ada03d40758db5001200c42c4850d0206037c10087351b4a066428185370766369c6d4833d06f236c2020cdb5001200c42c481d903f236940208d7e81d70024075800a8013056c0a781df1b2e076c6b687f5038a03d46d7816902de36dc0a480091b5a369c0bd833d075a097c13091411b1105ee116807682df05a46d7815b029e077c6cb85d7119209246c480bd006e1fd41798fcb224505a6adb814e82b7053c2a7862903b61fd431380f5127a0ffa0a7ca051b4a04ae6a184171b6904862d095e281eb36946d581691b6903ae0e280311b6a36942c480411afe07e420b8d42808336d40f1856103fa02b422e851d01a2107c6db857108a636c49e7804103ce36a2069c52f20be0f24363863901a61ab46cb8daf0bb24ce2069c52f12cd02d60ba810e814b0a1c14483868133169c2e58479273900c683580990062392a051d05f00ed)) (q (ReplayFast.packedGroup 6 0x188c2e140258a5a49544704005804a00ac08f80050b22394a002c045272a047c012802b000a2c34136809f03aa187c0158025074600e4002807f01e2013c14291b10c7a043a027c039004a136426a804f0422476406f4045823e00e4012802b000a017403b8111063500e601c811e807b024c0844039804a00e40158e2e8073009401c804503ae00f2022c025005600146cd826c807b00ac002810f0c4a022201cc02b004a2c32010c5e90c3a136401084d4804b009402981b4804b00942c9817500b500960298025008a047a012c0390c5600f40158005073e00941e1805500b700e401e807680a7014c2c9805300720f0c0d140558fc2047a029c039007a0014088805c809f18ac0814039809e18b40159151000a07f40298233034a187c01c862502a5014e00292c100a601aca77819f071d014e0029151040e0172027c1b50c56013c0e38005153501160158131036d00ae0fd802b01b20112028cf1502a23cb2023cf0100b90116312839b23b200ac316861f000a0a840a981fb008a0c4417b8055057101160fd826f014500ce525805c805700ac01981b504dd00ce0e3800500ee06d4084805700660374191402b8212005c5944005800a1fd4015800503f207ec01a80450116018c15d861f028600140fd87f520bd01160bc8004805709bc03b4005805600140ec820904b6025c7e1802b000a0764315819b05e608140fb820902fa052c12d92c90c3e011405f84d9105211a2022c02b000a076473a400580561fd4264825b033606740028d1b1a320cac0d740058c560014027402b8c4a0014315862d0352016c02283d30c5618b4023805106ea09e430f802b052a54ac029821300da060c0dc8017248101b63e793230b9a1afc58e809114b5016e316862b14e623c40288047005600148a88e1280a7556449f4051805612ba023c62d099200ac31580450fea068c1a080052b5a016c25740058fea068c0228005007a0f0c03b81c9023d00ae31287f50c5a18ac002861f005601dc08291df2a3e317c2e9952a8057187c3fa81a3033618b43158045007a047c03a834103c201bc8ec802b08d2011c26a84d901be01b2023c053008e07dc3e3402b808a18ac31687f50346066c0ce861f023e00f403a834103c201bc8ec935103fa0274162828500560144230850717160a64744409d81d640f47c781651fee477c11f406f807a005c0b9821100da0e8ca8f806e80eb0a549e5911f01f2057468c805b275e030202fc35122a61c2201cc1f720e9008609280de803b00e44ad4005800a0a7c08f87f5003a0114002805f026a00840fc81c503b2027202fc7f500be42bc316861f023e0074a69803d000a06dc1368e990056454487f81fd00a237e40369117014210eca57405f8fea18b430f811f003a534c01e800500be454401081fd036e0764102805100ea158470e83b71eed014619d85c300a24d2486e4075823e017c0db802b007a45442c1806d09b2055c58083991c2a38dc7a182011eed00ae01e849102e201b42684021803a00f48a887f50c5a187c00281fb23464664111803127a24d2403680211e161244580401d823e1fd42c9801d00ee017c0158175036d00ae2c981fb044600d46b38056800b001403b84c9023e1fd4015805f034646941a9402b800a007603b87f5025a442a002c1cb023e01d400287f500be066ca69803d0992031c0d192351a36187c7d3822701ee1722002c7f5000a2b4c71c40058056001431687f5023e01d402f819b022a05040fd8625227a005c93c828503ba00744fb88d70b86108c689402b807a1fd408f807500be45440cd94d3067a4cec72e81fd1a9e06dc30f86250c5a145470e82e509aa13644ed8fa70546122421594f31d0e00ac74d85970d8a1a0437e856d03d101d63fa90250c3e01d474c81fb0c5a00c408a818d05ed01d63fa861f1bf24094a6984c9023e01d4050862d0c4a235c0d981b1227a02dc88884d509b209b495c9118813b017c8658f8921c6524c7ad405b878604841b3814d067a0ff4137862507860ff42c1884722c203f473484650a5a187ca7988a302ce077402d809d023e3a3405881b70336067484588e102aa1cec1c487112a8610ac24141679392047a090c3c3108e45840a681210211057e71d813b1c5638e471786c082772b4c59f811e826302c40eb89c88087038c04a813b02be010c09887dd042a0cf41368187000104c604a80e3074603140c74043812a038c1d18e5302ce057c09d83a5076e079c838836703c6394c1b3826d074603fc19e81930036010c2e984870e1e1ce40e787b1006e48d43c4852d02624d740ec90fb24aa13ec22b87bd0469079e04a83170fba0dba0c3c5d3283a4f640c3416782be025409d80e307461f740b381e3842a063e22d81930036496c0a48b79053e05f440791df03c5059e3ee826d06de18ac19e801b0ba6010c243870f0d961ce4a0e81cf1c1e2e640ec82930289010e2d2842b008602fc9bc415f81c62c3209dc0e3021d0256049811f00ee025407187dd0635025603b8193012a189cad8848b06a614a414094110275025604980ff0036190c03b811f0326189c04a84e51d1a02c41e1835b069e059c83b83b91ca102560ba828128221dfc2ee8180812718ac08f86270c42064c08580ef2a8a024ca2480770c5e0254346932f08ba0c6a04ac18f2906) (ReplayFast.packedGroup 6 0x1143118af6808b043c022896d15b2024c4628217028e294c95b8aae808b129402280fd0536043a07ec093118a08744f240458212043c07e8191002e25b408387bf24be0112083c8c5030a04ec572862326222bdc0b082d9294e2abc050813281fb03f4314807881fb024c10f88c480d301a44648627020d01a60b380fd1182172c083862111960f4c45d856f0c5e01e4173801b2b6221fc0aa88bf097a230c36c85eb0b0a01a20aac5d10856529c23c94d881fb041c0b388bb02aa03f43da88b882cf041c10f815d8c5e01e201dd3ed00763472094c1df0185032600c81fc80e32e940388b3b012e23d45bf801b131e051c3108bac80e3049c04b8621175a01c407480c9252a0794a1a8129093e3fdc0d592c082532dfc47a898f00f601e425e94bd171e529c0678e9d162604a20adc2dd05b2054203ac0b307b202a2037c07500dd056602e80e1855a07b40dd4005800a0382017c005005d055e002820c82ab00140ad40bd800a02f20a8c00513bd053e002816e81eb001407a414d800a0b0a0a5c005046d051600283188007001400140e5800a03920a1c005048901660028058828300141ab413d800a0c1a09ac00504e904c600281a6824b00142a54123800a19ca053c005014d048600290e4823b00148ba4117800a066208ac00523a5044600288d4821f00140ac410d800a18c2083c00518d9041600289608207001440d40fd800a2b8a07cc005102d03de00283ca81d7001444740e9800a0512071c0052551037e002934281b30014a9440cb800a25f2064c0052245031e0029420818700142ac40c1800a25ba05dc005154502e60028ab0816f001453a40b3800a2e1a058c005151902a600288f281470014463409d800a263204bc0051751024e0028af28123001459c408b800a2e7a044c005152d021e00288ac80ff0014532406f800a2bea036c0051521019e002895e80c7001452e4061800a2e5a029c005080101460028ada808300145d54039800a2a6201ac00515e1007e0028a8e8003038c06281a324b6052400b801f01fe040414a829b053e45042e1934908b600e4000930d0381000600b801f01fe040492d829b052a450414f80390b86116c2159349018a00dca0382f705ca267482f81fd006200240fa80010d8207fc01a4039905a048c8f340358b12143433b8f2c803f00d400f803901fe04043e0882d0c0e07f201cc00508b60ca431084010639007e002803508b6496c310801f07fa325201ac61d24b6147401b801705fa07cc07386b3101e4a8c080829b017602e415291a905c253f2019c20900b900ae019805680330064310800503f60064003938d005602f402e402b83f200d461b402786e606fa00cc041005610ac0fc803503f6117408f806101a200641e9811d26761dac1e9894303b200c489580092ae600040288029015214344c04019808200e4020845d223e0184020819d005610ac0fc803503f62b4c4a181d90062002400c8fcb00c61c749c68f9880330014029811f03f600ac215806100822b4c0ec8009006a250c01880010ade07140fc801905da18bc01380671e663cb41ce87411e620f0c7974067901602cc7b6401980c207ec0208009006a250c01881d9033a00ac21581f900c64acc00c82031c46009c0bf8b6080c700144ef816f10c240e44058f3a80a7018408f802b006a07ec033805300da018c083406d9fba0c24262933a80a700140338041005600d40fd81d91f961c7402988d480cf010403381d900d9019e0028061023e07ec03388d5020e06b47ee406780c207e401a81fb0c5e0a9c5ae80670ace04f2036c061008200d40fd806d023e01bc7ee8fcb020d01be002806725820a9c46a406d800a07ec020802b085607e401a89431f9623549598019055a009c3db8b60800300044058f3880c301040fd8fcb00c1009e002811f07620ff48d180271baa030c4058ede80c301b4020802b03f207ec22e806f00c2006418784b280eb087c4654061800a4d0c03088d480df01b40fc81fb251d01b600280350116018c17b908f12c1018e0fd8fcb008101861648236808b0014810404180ba091c01581f9006a0104af684f7008a1174230404581923e643de82068083001402081f900ba4acc12381fb08ba281402292a90c5e4c4c0704045800a0c2c0e68061049641bc2c481c301c90106123802b03f207ec0228063000a0104002845d00ba4acc04f862f07be0ff46f14063800a281402e92b3013e2324954862f1f6e4acc215805b06be174c433405b800a0ff2022c045000a01740fc81fb2bda4aa427d810c808b001402e81f903f657b427d810d008305142d490e4805707e401a81fb08ba01140158087264a00140038ff30c8e540c2e1859d0c52105411c80410196076c313814e8083001446a823726ea4d0c44e82c9045603447cb843d1f3500ae02281f9006a07ec22e808b00c600ac02d80050c46497c020402b9fe64e9401582f680c700d499d811f008a07ec08e8a7f01d1016e30e929e808b011402e817903f207ec22e95ed09ee13ec02d8205021a0abcad3405b800a05141e592a90b560734067805580aa001402d898d043221f202dc21d043621c202ac005022d01160228179006a07ec22e8fcb15a607640278053855a022a027c005014e4dd489183632685011622e8168807311743c3402b8c52))) (q (q (ReplayFast.packedGroup 6 0x1bc435d858129ae01e41f780b3042e23a2004c025192a00940ec82950336067400c804f019201c403c8025033a0a540ec804f0032066c0648071038a0cf404e807b00b225ec004803101a200a401d8e0d02c63cb2027d1d924ce07dc037804f0c0e018a027d1d9009e118c23081650c1240f2038d2670c42064c1f7854722a2025c9d780a68097188403c402582a60094001801902123464066803506de015402e82cd29ae019c35d81f70d3601bc491822904b100960a98125006a000c1b7805500ba0b3405e81f7011607dc02e82a101e20064320804b006e04041748025010a11a2025c04b00e102f601780c880e301740fb807100b502ee92b8032801f4a0c007401183fe004205cc0e1001d02de0ff815a809f07fc0274025804a003a058c12f001d01760ff805c815707fc05e40a983fe0542053c1ff029d02960ff814a81470bcc007409d861a003a041c083001d02660cb800e812f0ab4007409583fe029a049c1ff02390246780800e811f418c007408d9d62003a045c205001d02260ff8104810f07fc0754085a3f2003a00ac015001d0206042800e80ff292c007407ba592003a03cc1ff01b101d6983800e80e34acc007406f8406003a036c1ed001d01ae0d5800e80d3087c43740679c5200c47f480d31fb10196052800280c75384172406183464d440134053867a014c1a9404580a6004a01cc0f90086040a006c00d023d007e303813c803b4adc007401b83360644008925f0f910046317805d0c520adc311918d0285003e00f862f003600e453b811f003e188407a8a79006a003c00e84b71d79003e00d801f0c4229e408f800f11421dcc3368011003900e6313801e802301ec25b82d30271003e0078399003600740678034801f033400d805d001e1e1c53b400f8036228400f801d030a188453c800f14e203d408f807b002237a2007c01b001e299c00f801d097a0a5c537847b0036007c3108a7901ea047c25b9106801f174400d88a1003e00740c280b70c4229e402e913b14b209fc01a80f5023e16a45e282d307ca01ec25b8061001e0e0c75e866b07de29c43b9928914d612f48e886f102da49d200fc01b14e6024c032401b803600d400f82ed00721884022811105f6029a022c0452242007a00dc01b00c6001c54a4063802e062c00d804500ba17c48d3827d15250116313803985da036200fc01f00721884036401f80ba007c03182952a8a01b200fc05d04be01ac0348089050617c4036801b00ce521c35c874b0d761a8c035825f006a16a402285ff003e049c04080b1258e08a419982bc80d7021c0c4807700de022403682830b9a01ac00d839900ce521c35c874b006a16a43e785ff08f6007c14b80b080df189c036406b99b2019c00d806c80d3153c14f836f26a60782032c0610c5e01943118a95115601b44ae81471505018644f807f00c2087c53040618c5e298a021c54f013d01060bb81d2804701dc08f8053018e03b2001c003022e01ba001c09f0046000c04a402380960422008c2d30069000e08f801b013e000c310806f0022008c03780e90242087429a88e9091e23ba011c023095a02a404e80410166022c04b807b030a023c353811306ee1c6438d871f0ec2197437586ef0cde02ac1dd83bf251207440ea86150bea176a008c003008601741f780110415010e1f78621000606f2011c07100e9000e0018193008643dc8ef8497083a4a4439b832d00d600dc0114043800603cc0214003800603a2021c5e3008648da001c06100061884034407187ca0882034c06f11ee055c07b856f02a90186001801b0c4201bc25e86272b6201c41e983ef0a6a01a48e8915127a20afc030803480d301bc29a83d3006a0bdc030c28b062a23da001c1930036188403780a9013a01040c2807b096e000c25e86272b6201c41f78061012201a40994061a3a24544a3e812723260bfc7fb810b030209a4842919b0015000e31080410036027425b80a900f6061403080030c4e01c423c85a70266024402e94330b8607ec749406f941e006c08d8a0f0c42285407280e91112253c0c28a071a9615bc0a382a913ea01bc03c81eb0ade18842e88127006a16a488785c323ba496425e8cd480df03944a78889141e188450a8a07028e27d4154856f1a96046c037808d097a50cc0fd8e96811b03945078621142a253c4448a070ade352c0c28079941a0c446f4406f81ca283c3108a15140e15bc6a580e90ba228242d38479141602342e18e9c80d316a401a4051825a375a022c089007201fc5e28062801f003c0fd9054806b01140ae8069043e0144034821f05da038c06f8135008a44ec0a0862100de062407e80c105a20bc435f866d0d761a8c46480bb0b9a04fc3f1816b022602e413281a1006901a60348627008901a60228621119601a400d886d096e22ea034c0690c5e0112034c0791192011431088cb01fa21b443f834b00d222fca5380e301460a5413c88b3013224245fb88c10bd617b423e88c3116a020445c40a3919201e41a580450c42232c071887f2276235ca248099118101a607e8079008a188443f886d119201a413c954511ad01a6022842b014618844658069290e1aec35c86bd026e1d843a5874f11860a5c25e88c12b6214cc45c83ef117622f42b7857d0c06441c2e9858e81fb006c022409385b23f2c02e4045821e) (ReplayFast.packedGroup 5 0x2a200dc00700ee07dc00481e10346317c90789d3012202dcaca40158c42008a004c09f000e01dc14f800880230de4005c31b023d0026003800b056a366400c813b1432473c004835b1cce38ac7fd83f907860ef421b8fee8017001c314800b010200d400881db00f602640a68109007a4b3c68c83f900de02c40fb8f928023001c0f084fd0f0e015c0a4817a8017001c01e862900f100260c994492295001e00880070012006a003c00b0022001c01c8015231a27ca00ac00b006e002402e801103220abc68c91cf22e601d40ac4011800e00240218131002247ec0498009000e00d402181310022366c0cd8081012e1f240c989d48023001c00480111b3607140218131003203ec09d82b5002a051431080ab0c42003c4bd40159fd229547ec8825051d0046003800b006e466c0fb88070012010c68c806f0022024caa2804c8023002c003880703ee002468c806f239e072c28d80430096018c0548f6b04023caa005c109001300243ee80068013001c0ef809f000e499c0988032800f008400b80070c52001c004801b0012008400381911a32463408580ef006e45cc00880b88013001c14d802104f200d406680070526188c0048e27001603940088a35070e007403d8885129a252c12e81850d3a1bc41b78317078228ac51786f913f500260038021006e0374004801100290026010800705260022010c0210211009614d805c8043001c149829b0322035493380ba800f001c0128037002e00a42f4801924b605241b7920303c2477c3138049108e008423440298256001a012c169000f0094003803500ca024c89d8078804b00940038279002e00d403281e100d600a40f78aa08053001c01a8065004a00dc06e80a2804b49cc0034009a36a13dca314007803200940cd800902760784018803b0c42001c01480e7056a02fc8ef8e8923ca028471c8e3b1c66017c716884702bd00ee0188009004a066c00c8029002e07cc07382b5239e07bc05f8079010640f48ef8a9f1d1100c6012800903c200c4310810901ba066c00c837306de00ec0fb80ab011d00c600480250212037493c81e103360064018837306de00ec0fb808f0112019a01dd1cf00e6016a018c009004a0784a24878880530424004c02503b20a540cd80190012062c00b80072482151c05380968013009464a8009020203fc000802503b200d400c8029019220b401881450076025416380a5009e07cc01f404f8c4203fc3e0878319d900ee000819b0032027405180cb01ba02fc034898700fa19f405080da806301840f8402980120334012819d006a0afc0fb808d012a0dbc18b804b07a602a412e869d0d36)) (q (ReplayFast.packedGroup 4 0x1884004800706020112005c001000e006400a40018012001c009803500020c04094813d001601dc50c853d045d002e0048007033a00041078129022a004c064800b006e01040ca89f28003004c064800b006e005c000814903c200440d14017800e01dc00e81d90026002c82f80171f96051200ec013006a006e82f8c5f04a616f2009c0070036004c09181a28027006c0058009000e00d40fb801d011601dc00f81150252004c50c92910042480405b824927ca035a010c009000e0e14043401f8036068a00ec00b0012001c000801f03c1006e0058009000e0074010819d26ba0c0400d4021800e002418081e103ee024400e807718be0a6c054401d801600dc00480070002007c2e181e108b212a406e808e8023001c254920f00da3dd2005c01d000e006400580c5002a007400580c50346009c003807700320674004801112e9002e0038077004200d4004800b060228640578251045d002e00380770032078401381a3234a002a010c01d000e067400481f7003e0ebc03b80270346008c01080530c4225d2010c60b0041008e003802c80431384086401d8212077c0038077004200d400c8119068602d401183850039008e0ec819b000e027404b807f23123dd2010c10903be001c0fb801903460244012801d800e01dc62f8009002a) (q (ReplayFast.packedGroup 2 0x470a006c009000202b4005c00700ee001c000800b003200240618051143600d4008905f18be093402e800f209e0032005c0010016004401a8009000e030c08c83430466017403d800f00fe3e747be40118012001c00080c303ee011c02b400b8012001c00080c300ba00d400d805703ee0242000c00b0002) (ReplayFast.packedGroup 1 0x700120004061800b00ee000c0c8925b249200aa001c00700ee00d400480010186000c007800d0136001402a81f7059a00ba007c00b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30322 : (runProg 6 (evenMask 217) (s30322,get4 s30322 0) p30322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h72 h76 h82 h86 h88 h90 h98 h102 h108 h118 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4512,Z7657,(R u1 Z3 1)⟩,⟨(R u24 Z1130 24),Z5255,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5800 u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R Z3201 u64 64),(R Z6891 u98 98),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4769 u72 72),(R Z7742 u98 98),(R Z271 u22 22)⟩,⟨Z1399,(R Z5474 u102 102),Z1399,Z1399⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6015 u68 68),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3517,(R Z7020 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4864 u48 48) u72 72),Z7841,(R u76 Z603 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5601,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z6599,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3701,Z7160,Z3701,Z3701⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5137,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1897,(R Z5724 u102 102),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6786 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨(R Z3984 u72 72),(R Z7469 u108 108),(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4588,(R Z7683 u118 118),(R u65 Z32 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5275,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2128,Z5817,Z2128,Z2128⟩,⟨(R u128 (R u127 Z3293 127) 128),Z6964,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4802 u72 72),(R (R Z7759 u98 98) u108 108),(R u24 Z365 24)⟩,⟨(R Z1442 u90 90),(R (R Z5517 u48 48) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6099,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3574,Z7065,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z657 79),(R Z4882 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,Z5636,Z1789,Z1789⟩,⟨(R u49 Z2597 49),Z6659,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3742,Z7329,Z3742,Z3742⟩⟩,⟨⟨Z917,(R (R Z5161 u48 48) u102 102),Z917,Z917⟩,⟨Z1932,Z5746,Z1932,Z1932⟩,⟨(R u113 Z2958 113),(R Z6826 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4160,(R Z7586 u118 118),Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4657 u48 48),(R Z7703 u118 118),(R u65 Z126 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5307 u48 48),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2147,Z5840,Z2147,Z2147⟩,⟨Z3326,Z6984,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4820 u72 72) u90 90),(R Z7782 u108 108),(R u65 Z446 65)⟩,⟨Z1501,(R (R Z5538 u48 48) u90 90),Z1501,Z1501⟩,⟨Z2378,(R Z6331 u108 108),Z2378,Z2378⟩,⟨Z3619,Z7117,Z3619,Z3619⟩⟩,⟨⟨Z704,(R Z4901 u72 72),Z704,Z704⟩,⟨Z1820,Z5665,Z1820,Z1820⟩,⟨Z2681,(R Z6719 u68 68),Z2681,Z2681⟩,⟨Z3811,(R (R Z7357 u98 98) u108 108),Z3811,Z3811⟩⟩,⟨⟨(R Z967 u81 81),Z5191,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2002,Z5762,Z2002,Z2002⟩,⟨(R Z3013 u90 90),(R (R (R Z6843 u68 68) u98 98) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z4244,(R Z7613 u108 108),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4716 u48 48),(R (R Z7725 u108 108) u118 118),(R u65 Z221 65)⟩,⟨Z1343,Z5443,Z1343,Z1343⟩,⟨(R (R Z2186 u98 98) u108 108),Z5861,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3413,(R Z7000 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4845 u48 48) u72 72),Z7814,(R u76 Z496 76)⟩,⟨(R u86 Z1540 86),(R (R Z5562 u48 48) u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u128 Z2494 128),(R Z6535 u98 98),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3665,(R Z7134 u98 98),Z3665,Z3665⟩⟩,⟨⟨Z721,Z5101,Z721,Z721⟩,⟨Z1836,Z5707,Z1836,Z1836⟩,⟨(R u49 Z2707 49),(R (R Z6743 u68 68) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3860,(R Z7413 u98 98),Z3860,Z3860⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5228 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2042,Z5781,Z2042,Z2042⟩,⟨(R u128 Z3108 128),(R (R Z6867 u68 68) u118 118),(R u128 Z3108 128),(R u128 Z3108 128)⟩,⟨(R (R Z4408 u48 48) u90 90),Z7637,(R (R Z4408 u48 48) u90 90),(R (R Z4408 u48 48) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4528,(R Z7668 u108 108),(R u1 Z9 1)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z5261,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2104,(R Z5804 u102 102),Z2104,Z2104⟩,⟨(R u128 Z3219 128),(R Z6899 u118 118),(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4773 u72 72),(R (R Z7746 u98 98) u118 118),(R u86 Z290 86)⟩,⟨Z1407,Z5491,Z1407,Z1407⟩,⟨Z2295,Z6031,Z2295,Z2295⟩,⟨Z3525,(R Z7025 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4870 u72 72) u102 102),(R Z7845 u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1725,Z5607,Z1725,Z1725⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6615,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3718,(R Z7166 u108 108),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z766 15),Z5143,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1917,Z5732,Z1917,Z1917⟩,⟨(R u24 Z2872 24),(R Z6807 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨(R Z4012 u72 72),(R Z7486 u118 118),(R Z4012 u72 72),(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4608 u48 48) u102 102),(R Z7688 u98 98),(R u1 Z37 1)⟩,⟨Z1235,(R Z5284 u102 102),Z1235,Z1235⟩,⟨Z2135,Z5823,Z2135,Z2135⟩,⟨(R u128 (R u127 Z3297 127) 128),Z6971,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4807 u72 72),(R Z7763 u98 98),(R u24 Z372 24)⟩,⟨Z1468,(R Z5522 u90 90),Z1468,Z1468⟩,⟨Z2355,Z6143,Z2355,Z2355⟩,⟨Z3589,Z7075,Z3589,Z3589⟩⟩,⟨⟨Z669,(R Z4887 u72 72),Z669,Z669⟩,⟨Z1798,(R Z5648 u48 48),Z1798,Z1798⟩,⟨(R u113 Z2623 113),(R Z6675 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3756,Z7340,Z3756,Z3756⟩⟩,⟨⟨Z943,Z5167,Z943,Z943⟩,⟨Z1936,Z5750,Z1936,Z1936⟩,⟨Z2978,(R Z6831 u68 68),Z2978,Z2978⟩,⟨(R Z4173 u48 48),(R Z7590 u98 98),(R Z4173 u48 48),(R Z4173 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4672,Z7708,(R u65 Z130 65)⟩,⟨Z1292,Z5311,Z1292,Z1292⟩,⟨Z2151,(R Z5848 u48 48),Z2151,Z2151⟩,⟨Z3353,Z6988,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4824 u72 72) u90 90),(R Z7790 u108 108),(R u65 Z452 65)⟩,⟨Z1507,(R (R Z5542 u90 90) u102 102),Z1507,Z1507⟩,⟨Z2386,(R Z6431 u108 108),Z2386,Z2386⟩,⟨Z3635,Z7121,Z3635,Z3635⟩⟩,⟨⟨Z708,(R Z5059 u90 90),Z708,Z708⟩,⟨Z1824,(R Z5673 u102 102),Z1824,Z1824⟩,⟨Z2690,(R Z6724 u68 68),Z2690,Z2690⟩,⟨Z3817,(R Z7368 u118 118),Z3817,Z3817⟩⟩,⟨⟨(R u24 Z976 24),Z5212,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2016,Z5768,Z2016,Z2016⟩,⟨(R Z3017 u90 90),(R (R Z6847 u68 68) u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨Z4332,(R Z7621 u118 118),Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4751 u72 72),Z7729,(R u65 Z232 65)⟩,⟨Z1369,(R Z5455 u102 102),Z1369,Z1369⟩,⟨Z2212,Z5866,Z2212,Z2212⟩,⟨Z3451,(R Z7007 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z512,(R Z4851 u72 72),(R Z7824 u108 108),Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5571 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6551 u98 98) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3672,(R Z7140 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5106 u90 90) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5712,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2756,(R Z6764 u68 68),Z2756,Z2756⟩,⟨Z3866,(R Z7429 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5234 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2051 u48 48),Z5786,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z6873 u68 68),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z4436 u102 102),(R Z7641 u118 118),(R Z4436 u102 102),(R Z4436 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4552,(R Z7673 u108 108),(R u65 Z20 65)⟩,⟨(R u24 Z1189 24),Z5265,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2109,(R Z5808 u102 102),Z2109,Z2109⟩,⟨(R u63 Z3238 63),Z6925,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4778 u72 72),(R Z7751 u98 98),(R u15 Z320 15)⟩,⟨Z1425,(R Z5503 u48 48),Z1425,Z1425⟩,⟨Z2326,Z6067,Z2326,Z2326⟩,⟨Z3551,(R (R Z7029 u108 108) u118 118),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4874 u72 72) u102 102),(R Z7849 u118 118),(R u15 Z621 15)⟩,⟨Z1735,Z5614,Z1735,Z1735⟩,⟨(R u49 Z2544 49),Z6627,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3730,Z7171,Z3730,Z3730⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5147,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1922 u102 102),Z5737,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u128 Z2902 128),(R Z6815 u68 68),(R u128 Z2902 128),(R u128 Z2902 128)⟩,⟨(R (R Z4036 u48 48) u72 72),Z7569,(R (R Z4036 u48 48) u72 72),(R (R Z4036 u48 48) u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4624,(R (R Z7692 u98 98) u108 108),(R u1 Z44 1)⟩,⟨Z1260,(R Z5294 u48 48),Z1260,Z1260⟩,⟨Z2139,Z5829,Z2139,Z2139⟩,⟨(R u128 Z3316 128),Z6975,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4812 u72 72),(R Z7767 u98 98),(R u1 Z411 1)⟩,⟨Z1479,(R Z5529 u90 90),Z1479,Z1479⟩,⟨Z2365,Z6159,Z2365,Z2365⟩,⟨Z3596,Z7100,Z3596,Z3596⟩⟩,⟨⟨Z690,(R Z4891 u72 72),Z690,Z690⟩,⟨Z1809,(R Z5654 u102 102),Z1809,Z1809⟩,⟨Z2656,Z6691,Z2656,Z2656⟩,⟨Z3771,Z7345,Z3771,Z3771⟩⟩,⟨⟨Z951,Z5172,Z951,Z951⟩,⟨Z1940,(R Z5754 u102 102),Z1940,Z1940⟩,⟨Z2989,(R Z6835 u68 68),Z2989,Z2989⟩,⟨Z4188,(R Z7594 u98 98),Z4188,Z4188⟩⟩⟩,⟨⟨⟨Z164,Z4688,(R Z7713 u108 108),Z164⟩,⟨Z1300,(R Z5424 u90 90),Z1300,Z1300⟩,⟨Z2155,(R Z5853 u48 48),Z2155,Z2155⟩,⟨Z3372,(R Z6992 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4829 u72 72) u102 102),(R Z7801 u118 118),(R Z481 u12 12)⟩,⟨Z1516,(R Z5548 u90 90),Z1516,Z1516⟩,⟨(R Z2395 u102 102),(R Z6475 u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3642,(R Z7126 u118 118),Z3642,Z3642⟩⟩,⟨⟨Z713,(R Z5069 u48 48),Z713,Z713⟩,⟨Z1828,(R Z5683 u48 48),Z1828,Z1828⟩,⟨Z2694,(R (R Z6729 u68 68) u118 118),Z2694,Z2694⟩,⟨Z3830,Z7380,Z3830,Z3830⟩⟩,⟨⟨(R u24 Z987 24),Z5220,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2029 u111 111) u119 119),Z5772,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3071,(R (R Z6854 u68 68) u118 118),Z3071,Z3071⟩,⟨Z4360,(R Z7628 u118 118),Z4360,Z4360⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4757 u72 72),(R Z7733 u98 98),(R u65 Z239 65)⟩,⟨(R (R Z1389 u95 95) u123 123),Z5459,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z5955 u68 68),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨Z3460,Z7012,Z3460,Z3460⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4855 u48 48) u72 72),(R Z7830 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1629 u64 64),(R Z5578 u90 90),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2518 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3686,Z7149,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z735 15),(R Z5114 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5716,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2774,(R Z6771 u68 68),Z2774,Z2774⟩,⟨Z3875,Z7441,Z3875,Z3875⟩⟩,⟨⟨(R u86 Z1057 86),(R Z5243 u48 48),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2062,(R Z5790 u102 102),Z2062,Z2062⟩,⟨Z3177,(R (R Z6877 u68 68) u108 108),Z3177,Z3177⟩,⟨Z4468,(R Z7645 u98 98),Z4468,Z4468⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4568,(R Z7679 u108 108),(R u65 Z25 65)⟩,⟨(R u24 Z1199 24),Z5271,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2115,(R (R Z5813 u48 48) u102 102),Z2115,Z2115⟩,⟨(R u63 Z3244 63),Z6939,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4783 u72 72),(R Z7755 u98 98),(R u79 Z344 79)⟩,⟨(R u76 Z1430 76),Z5507,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6083 u108 108),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3563,(R Z7034 u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z646 79),(R Z4878 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1770,(R Z5622 u102 102),Z1770,Z1770⟩,⟨(R u113 Z2569 113),Z6643,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3737,Z7304,Z3737,Z3737⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5153 u48 48),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1928,Z5741,Z1928,Z1928⟩,⟨(R u49 Z2921 49),(R (R Z6819 u68 68) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z4140,Z7581,Z4140,Z4140⟩⟩⟩,⟨⟨⟨Z88,Z4644,(R Z7696 u98 98),Z88⟩,⟨Z1277,(R Z5299 u48 48),Z1277,Z1277⟩,⟨Z2143,(R Z5834 u48 48),Z2143,Z2143⟩,⟨Z3320,Z6979,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4816 u72 72) u90 90),(R Z7777 u108 108),(R u65 Z434 65)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5534 u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2369 u48 48),Z6279,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3615,(R Z7105 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z696,(R Z4895 u72 72),Z696,Z696⟩,⟨Z1815,Z5660,Z1815,Z1815⟩,⟨Z2671,Z6707,Z2671,Z2671⟩,⟨Z3797,(R Z7351 u118 118),Z3797,Z3797⟩⟩,⟨⟨Z961,(R Z5179 u48 48),Z961,Z961⟩,⟨Z1944,(R Z5758 u102 102),Z1944,Z1944⟩,⟨Z3003,(R (R Z6839 u68 68) u98 98),Z3003,Z3003⟩,⟨(R Z4220 u102 102),(R Z7603 u118 118),(R Z4220 u102 102),(R Z4220 u102 102)⟩⟩⟩,⟨⟨⟨Z194,Z4700,Z7720,Z194⟩,⟨(R Z1309 u18 18),Z5432,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2172,(R Z5857 u48 48),Z2172,Z2172⟩,⟨Z3378,(R (R Z6996 u98 98) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z485 u12 12),(R Z4838 u72 72),(R Z7809 u108 108),(R Z485 u12 12)⟩,⟨(R u86 Z1528 86),(R (R (R Z5555 u48 48) u90 90) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2400 u102 102),Z6507,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3649,(R Z7130 u98 98),Z3649,Z3649⟩⟩,⟨⟨Z717,(R Z5088 u90 90),Z717,Z717⟩,⟨Z1832,(R Z5694 u48 48),Z1832,Z1832⟩,⟨Z2698,(R (R Z6738 u68 68) u98 98),Z2698,Z2698⟩,⟨Z3848,Z7392,Z3848,Z3848⟩⟩,⟨⟨(R u82 Z998 82),(R Z5224 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2034,Z5776,Z2034,Z2034⟩,⟨Z3091,(R Z6860 u68 68),Z3091,Z3091⟩,⟨(R (R Z4388 u90 90) u102 102),(R Z7633 u98 98),(R (R Z4388 u90 90) u102 102),(R (R Z4388 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨Z251,(R Z4762 u72 72),(R Z7738 u98 98),Z251⟩,⟨Z1394,Z5463,Z1394,Z1394⟩,⟨Z2245,(R Z5999 u68 68),Z2245,Z2245⟩,⟨Z3500,Z7016,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4859 u72 72) u102 102),(R (R Z7835 u108 108) u118 118),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5584 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6583 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3692,(R Z7156 u118 118),Z3692,Z3692⟩⟩,⟨⟨(R u79 Z744 79),(R Z5129 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1892,(R Z5720 u102 102),Z1892,Z1892⟩,⟨(R Z2778 u22 22),(R Z6776 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3882,(R (R Z7451 u98 98) u118 118),Z3882,Z3882⟩⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z5249 u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5795 u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3197,(R (R Z6881 u68 68) u118 118),Z3197,Z3197⟩,⟨Z4488,(R Z7649 u98 98),Z4488,Z4488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4516,Z7660,(R u1 Z4 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5257,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2083,(R Z5801 u102 102),Z2083,Z2083⟩,⟨(R Z3203 u64 64),Z6894,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4770 u72 72) u90 90),(R (R Z7743 u98 98) u108 108),(R Z272 u22 22)⟩,⟨Z1401,(R (R Z5477 u48 48) u102 102),Z1401,Z1401⟩,⟨(R Z2266 u12 12),(R Z6019 u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3519,Z7021,Z3519,Z3519⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4865 u72 72),(R Z7842 u118 118),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5604 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z6603,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3703,(R Z7161 u118 118),Z3703,Z3703⟩⟩,⟨⟨Z758,Z5138,Z758,Z758⟩,⟨Z1911,Z5727,Z1911,Z1911⟩,⟨Z2859,(R (R Z6788 u68 68) u108 108),Z2859,Z2859⟩,⟨(R Z3992 u72 72),Z7471,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4596 u102 102),Z7684,(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5281 u48 48) u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2131,(R Z5819 u48 48),Z2131,Z2131⟩,⟨(R u128 (R u127 Z3294 127) 128),Z6968,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨Z366,(R Z4803 u72 72),(R (R Z7760 u98 98) u108 108),Z366⟩,⟨Z1447,(R Z5518 u90 90),Z1447,Z1447⟩,⟨Z2348,(R Z6131 u98 98),Z2348,Z2348⟩,⟨Z3575,(R Z7066 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z658 79),(R Z4883 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1791,Z5638,Z1791,Z1791⟩,⟨(R u49 Z2598 49),Z6663,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3745,Z7331,Z3745,Z3745⟩⟩,⟨⟨Z938,(R Z5162 u102 102),Z938,Z938⟩,⟨Z1933,(R Z5747 u48 48),Z1933,Z1933⟩,⟨(R (R Z2961 u123 123) u125 125),(R (R Z6827 u68 68) u118 118),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩,⟨Z4164,Z7587,Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4660 u48 48),Z7705,(R u65 Z127 65)⟩,⟨(R Z1287 u81 81),(R Z5308 u48 48),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2148,(R Z5843 u48 48),Z2148,Z2148⟩,⟨Z3327,Z6985,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4821 u72 72) u90 90),(R Z7787 u108 108),(R u65 Z447 65)⟩,⟨Z1503,(R Z5539 u90 90),Z1503,Z1503⟩,⟨Z2380,(R Z6343 u118 118),Z2380,Z2380⟩,⟨Z3620,(R Z7118 u98 98),Z3620,Z3620⟩⟩,⟨⟨Z705,(R Z4902 u72 72),Z705,Z705⟩,⟨Z1821,(R Z5668 u48 48),Z1821,Z1821⟩,⟨Z2683,(R Z6720 u68 68),Z2683,Z2683⟩,⟨Z3813,(R Z7359 u98 98),Z3813,Z3813⟩⟩,⟨⟨(R Z969 u81 81),Z5192,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2004,Z5763,Z2004,Z2004⟩,⟨(R Z3014 u90 90),(R (R Z6844 u68 68) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z4252,Z7615,Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4720 u48 48),(R Z7726 u108 108),(R u65 Z225 65)⟩,⟨Z1363,(R Z5450 u48 48),Z1363,Z1363⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5863 u48 48),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3417,Z7001,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z498 76),(R Z4846 u72 72),(R Z7815 u118 118),(R u76 Z498 76)⟩,⟨(R u86 Z1546 86),(R Z5563 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2495,(R Z6539 u98 98),Z2495,Z2495⟩,⟨Z3666,(R (R Z7135 u98 98) u118 118),Z3666,Z3666⟩⟩,⟨⟨Z722,(R Z5103 u90 90),Z722,Z722⟩,⟨Z1837,(R Z5708 u102 102),Z1837,Z1837⟩,⟨(R u49 Z2719 49),(R Z6745 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3861,Z7416,Z3861,Z3861⟩⟩,⟨⟨Z1023,(R Z5230 u90 90),Z1023,Z1023⟩,⟨Z2043,(R Z5783 u48 48),Z2043,Z2043⟩,⟨(R u128 Z3110 128),(R Z6868 u68 68),(R u128 Z3110 128),(R u128 Z3110 128)⟩,⟨(R Z4412 u90 90),(R Z7638 u108 108),(R Z4412 u90 90),(R Z4412 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4536,Z7670,(R u1 Z12 1)⟩,⟨(R (R Z1181 u95 95) u119 119),Z5262,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2105,(R Z5805 u102 102),Z2105,Z2105⟩,⟨Z3222,Z6900,Z3222,Z3222⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4774 u72 72),(R Z7747 u98 98),(R (R Z295 u72 72) u102 102)⟩,⟨Z1409,(R Z5495 u48 48),Z1409,Z1409⟩,⟨Z2300,Z6039,Z2300,Z2300⟩,⟨Z3545,Z7026,Z3545,Z3545⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R Z4871 u72 72) u102 102),(R (R Z7846 u108 108) u118 118),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1728,(R Z5608 u102 102),Z1728,Z1728⟩,⟨Z2541,Z6619,Z2541,Z2541⟩,⟨Z3725,Z7167,Z3725,Z3725⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5144 u48 48),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1918 u102 102),(R Z5734 u48 48),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u24 Z2875 24),(R (R Z6808 u68 68) u98 98),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨(R (R Z4016 u72 72) u102 102),(R Z7488 u118 118),(R (R Z4016 u72 72) u102 102),(R (R Z4016 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4612 u102 102),(R Z7689 u98 98),(R u1 Z39 1)⟩,⟨Z1236,Z5285,Z1236,Z1236⟩,⟨Z2136,(R Z5824 u48 48),Z2136,Z2136⟩,⟨(R u128 (R u127 Z3298 127) 128),(R Z6972 u98 98),(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨Z375,(R (R Z4809 u48 48) u72 72),(R (R Z7764 u98 98) u118 118),Z375⟩,⟨Z1469,(R (R Z5523 u90 90) u102 102),Z1469,Z1469⟩,⟨Z2356,Z6147,Z2356,Z2356⟩,⟨Z3591,(R Z7080 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z671,(R Z4888 u72 72),Z671,Z671⟩,⟨Z1799,Z5650,Z1799,Z1799⟩,⟨(R u113 Z2624 113),(R Z6679 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3763,Z7342,Z3763,Z3763⟩⟩,⟨⟨Z948,(R Z5168 u48 48),Z948,Z948⟩,⟨Z1937,Z5751,Z1937,Z1937⟩,⟨Z2981,(R Z6832 u68 68),Z2981,Z2981⟩,⟨(R Z4176 u48 48),(R Z7591 u98 98),(R Z4176 u48 48),(R Z4176 u48 48)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4676,Z7709,(R Z139 u68 68)⟩,⟨Z1294,Z5312,Z1294,Z1294⟩,⟨Z2152,(R Z5849 u48 48),Z2152,Z2152⟩,⟨Z3355,Z6989,Z3355,Z3355⟩⟩,⟨⟨Z455,(R (R Z4825 u72 72) u90 90),(R Z7794 u118 118),Z455⟩,⟨Z1510,(R Z5544 u90 90),Z1510,Z1510⟩,⟨Z2387,Z6435,Z2387,Z2387⟩,⟨Z3637,(R Z7123 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z709,Z5060,Z709,Z709⟩,⟨Z1825,(R (R Z5676 u48 48) u102 102),Z1825,Z1825⟩,⟨Z2691,(R (R Z6726 u68 68) u108 108),Z2691,Z2691⟩,⟨Z3823,Z7370,Z3823,Z3823⟩⟩,⟨⟨(R u24 Z977 24),(R Z5213 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2024 u111 111) u119 119),Z5769,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u63 Z3024 63),(R Z6849 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4336 u102 102),Z7622,(R Z4336 u102 102),(R Z4336 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4753 u72 72),(R Z7730 u118 118),(R u65 Z233 65)⟩,⟨Z1370,Z5456,Z1370,Z1370⟩,⟨Z2230,(R Z5869 u48 48),Z2230,Z2230⟩,⟨Z3454,Z7009,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z531 15),(R Z4852 u72 72),(R (R Z7825 u108 108) u118 118),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5573 u48 48) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6555 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3675,Z7142,Z3675,Z3675⟩⟩,⟨⟨(R u15 Z731 15),(R Z5107 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5713 u48 48),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨Z2761,(R Z6767 u68 68),Z2761,Z2761⟩,⟨Z3868,Z7433,Z3868,Z3868⟩⟩,⟨⟨(R u86 Z1051 86),Z5236,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2052 u48 48),Z5787,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u63 Z3127 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4456 u48 48),Z7642,(R Z4456 u48 48),(R Z4456 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4556 u102 102),Z7674,(R u65 Z21 65)⟩,⟨(R u24 Z1190 24),Z5266,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2110,(R Z5809 u102 102),Z2110,Z2110⟩,⟨(R u63 Z3239 63),(R Z6927 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4780 u48 48) u72 72),(R (R Z7752 u98 98) u118 118),(R u79 Z340 79)⟩,⟨(R u76 Z1426 76),(R Z5504 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2328,Z6071,Z2328,Z2328⟩,⟨Z3553,(R Z7030 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4875 u72 72) u102 102),Z7850,(R u15 Z622 15)⟩,⟨Z1736,Z5615,Z1736,Z1736⟩,⟨(R u49 Z2546 49),Z6631,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3732,(R Z7172 u118 118),Z3732,Z3732⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5148 u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1923,Z5738,Z1923,Z1923⟩,⟨(R (R (R Z2908 u88 88) u118 118) u119 119),(R (R Z6816 u68 68) u118 118),(R (R (R Z2908 u88 88) u118 118) u119 119),(R (R (R Z2908 u88 88) u118 118) u119 119)⟩,⟨(R Z4040 u72 72),Z7571,(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4628,(R Z7693 u98 98),(R u65 Z66 65)⟩,⟨Z1261,Z5295,Z1261,Z1261⟩,⟨Z2140,Z5831,Z2140,Z2140⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4813 u72 72) u90 90),(R (R Z7768 u98 98) u118 118),(R u1 Z414 1)⟩,⟨Z1490,(R Z5531 u90 90),Z1490,Z1490⟩,⟨Z2366,(R Z6163 u118 118),Z2366,Z2366⟩,⟨Z3598,Z7101,Z3598,Z3598⟩⟩,⟨⟨Z691,(R Z4892 u72 72),Z691,Z691⟩,⟨Z1812,Z5656,Z1812,Z1812⟩,⟨Z2664,(R Z6695 u118 118),Z2664,Z2664⟩,⟨Z3774,Z7346,Z3774,Z3774⟩⟩,⟨⟨Z952,(R Z5174 u48 48),Z952,Z952⟩,⟨Z1941,(R Z5755 u102 102),Z1941,Z1941⟩,⟨Z2990,(R Z6836 u68 68),Z2990,Z2990⟩,⟨Z4196,(R (R Z7595 u98 98) u118 118),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4692,Z7715,(R Z165 u12 12)⟩,⟨Z1301,(R (R Z5427 u48 48) u90 90),Z1301,Z1301⟩,⟨Z2156,Z5854,Z2156,Z2156⟩,⟨Z3373,(R Z6993 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4834 u48 48) u72 72),(R Z7803 u108 108),(R Z482 u12 12)⟩,⟨Z1519,(R Z5550 u90 90),Z1519,Z1519⟩,⟨(R Z2396 u102 102),Z6479,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3644,Z7127,Z3644,Z3644⟩⟩,⟨⟨Z714,Z5070,Z714,Z714⟩,⟨Z1829,Z5690,Z1829,Z1829⟩,⟨Z2695,(R Z6732 u68 68),Z2695,Z2695⟩,⟨Z3831,(R Z7381 u118 118),Z3831,Z3831⟩⟩,⟨⟨(R u24 Z988 24),Z5221,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2030,Z5773,Z2030,Z2030⟩,⟨Z3085,(R Z6855 u68 68),Z3085,Z3085⟩,⟨(R Z4372 u90 90),Z7629,(R Z4372 u90 90),(R Z4372 u90 90)⟩⟩⟩,⟨⟨⟨Z244,(R Z4758 u72 72),(R Z7734 u98 98),Z244⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5460 u48 48),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z5959 u68 68),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨Z3465,Z7013,Z3465,Z3465⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4856 u72 72),Z7831,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u128 Z1645 128),(R (R Z5581 u48 48) u90 90),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2522 49),(R Z6567 u98 98),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3689,(R Z7150 u118 118),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z741 15),Z5116,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z5717 u102 102),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R Z2775 u22 22),(R Z6773 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3878,(R Z7446 u98 98),Z3878,Z3878⟩⟩,⟨⟨(R u86 Z1058 86),Z5245,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2064,(R Z5791 u102 102),Z2064,Z2064⟩,⟨Z3194,(R Z6878 u68 68),Z3194,Z3194⟩,⟨Z4472,(R Z7646 u98 98),Z4472,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4572,(R (R Z7680 u108 108) u118 118),(R u65 Z27 65)⟩,⟨(R u24 Z1200 24),Z5272,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2116,(R Z5814 u102 102),Z2116,Z2116⟩,⟨(R (R u63 Z3247 63) u64 64),(R Z6941 u108 108),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4799 u72 72) u90 90),(R Z7756 u98 98),(R u79 Z346 79)⟩,⟨(R u76 Z1437 76),(R Z5510 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2343 u111 111),Z6087,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3566,Z7035,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4879 u48 48) u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1786,(R Z5624 u102 102),Z1786,Z1786⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6647 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3738,(R Z7305 u118 118),Z3738,Z3738⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5154,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1929,Z5742,Z1929,Z1929⟩,⟨(R u49 Z2932 49),(R Z6820 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4148,Z7582,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4648,Z7697,(R u1 Z91 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5300,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2144,Z5835,Z2144,Z2144⟩,⟨Z3323,(R Z6980 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4817 u72 72) u90 90) u102 102),Z7779,(R u65 Z437 65)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5535 u90 90),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2371 u48 48),Z6283,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3616,Z7106,Z3616,Z3616⟩⟩,⟨⟨Z697,(R (R Z4898 u48 48) u72 72),Z697,Z697⟩,⟨Z1817,Z5661,Z1817,Z1817⟩,⟨Z2672,(R Z6711 u118 118),Z2672,Z2672⟩,⟨Z3799,Z7352,Z3799,Z3799⟩⟩,⟨⟨(R Z964 u81 81),(R Z5183 u48 48),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1948,(R Z5759 u102 102),Z1948,Z1948⟩,⟨Z3005,(R (R Z6840 u68 68) u98 98),Z3005,Z3005⟩,⟨Z4224,Z7604,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4704,Z7722,(R u1 Z200 1)⟩,⟨(R Z1310 u18 18),(R Z5439 u48 48),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2181,(R Z5858 u48 48),Z2181,Z2181⟩,⟨Z3380,(R Z6997 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z486 76),(R Z4839 u72 72),(R (R Z7810 u108 108) u118 118),(R u76 Z486 76)⟩,⟨(R u86 Z1534 86),(R (R Z5556 u90 90) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6515 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3651,(R Z7131 u98 98),Z3651,Z3651⟩⟩,⟨⟨Z718,Z5091,Z718,Z718⟩,⟨Z1833,(R Z5698 u48 48),Z1833,Z1833⟩,⟨Z2699,(R Z6739 u68 68),Z2699,Z2699⟩,⟨Z3854,(R Z7395 u118 118),Z3854,Z3854⟩⟩,⟨⟨(R u82 Z1000 82),(R Z5225 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2036,Z5778,Z2036,Z2036⟩,⟨(R Z3093 u64 64),(R (R Z6861 u68 68) u118 118),(R Z3093 u64 64),(R Z3093 u64 64)⟩,⟨(R Z4392 u90 90),Z7634,(R Z4392 u90 90),(R Z4392 u90 90)⟩⟩⟩,⟨⟨⟨Z262,(R (R Z4764 u48 48) u72 72),(R (R Z7739 u98 98) u118 118),Z262⟩,⟨Z1395,Z5467,Z1395,Z1395⟩,⟨Z2250,(R Z6003 u68 68),Z2250,Z2250⟩,⟨Z3501,(R Z7017 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z556 79),(R Z4861 u72 72),(R Z7836 u108 108),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5585 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z6587,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3696,Z7157,Z3696,Z3696⟩⟩,⟨⟨(R u79 Z747 79),(R Z5134 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R (R Z5721 u48 48) u102 102),Z1893,Z1893⟩,⟨(R Z2779 u22 22),(R (R Z6777 u68 68) u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3885,Z7454,Z3885,Z3885⟩⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),Z5250,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5796 u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R Z3198 u64 64),(R Z6882 u68 68),(R Z3198 u64 64),(R Z3198 u64 64)⟩,⟨Z4492,(R (R Z7650 u98 98) u118 118),Z4492,Z4492⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4520 u102 102),Z7663,(R u1 Z5 1)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5258,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2084,(R Z5802 u102 102),Z2084,Z2084⟩,⟨(R u128 Z3215 128),Z6895,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4771 u72 72),(R Z7744 u98 98),(R Z273 u22 22)⟩,⟨Z1403,(R Z5478 u102 102),Z1403,Z1403⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R Z6023 u68 68) u118 118),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3521,(R Z7022 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4866 u72 72),(R Z7843 u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5605,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6607,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3706,Z7162,Z3706,Z3706⟩⟩,⟨⟨(R u15 Z760 15),(R Z5139 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R Z5728 u48 48),Z1912,Z1912⟩,⟨(R u24 Z2869 24),(R Z6790 u68 68),(R u24 Z2869 24),(R u24 Z2869 24)⟩,⟨(R (R Z3993 u72 72) u90 90),Z7473,(R (R Z3993 u72 72) u90 90),(R (R Z3993 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R Z4600 u102 102),(R Z7685 u118 118),Z35⟩,⟨(R u24 (R Z1206 u22 22) 24),(R Z5282 u102 102),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2133,Z5820,Z2133,Z2133⟩,⟨(R u128 (R u127 Z3295 127) 128),(R Z6969 u118 118),(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4804 u72 72) u102 102),(R (R (R Z7761 u98 98) u108 108) u118 118),(R u24 Z369 24)⟩,⟨Z1452,(R Z5520 u90 90),Z1452,Z1452⟩,⟨Z2353,Z6135,Z2353,Z2353⟩,⟨Z3578,Z7067,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4885 u48 48) u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1796,(R Z5639 u48 48),Z1796,Z1796⟩,⟨(R u49 Z2609 49),(R Z6667 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3746,Z7332,Z3746,Z3746⟩⟩,⟨⟨Z940,(R Z5164 u102 102),Z940,Z940⟩,⟨Z1934,(R Z5748 u48 48),Z1934,Z1934⟩,⟨Z2965,(R (R Z6829 u68 68) u98 98),Z2965,Z2965⟩,⟨Z4168,(R Z7588 u98 98),Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4664,Z7706,(R u65 Z128 65)⟩,⟨Z1289,(R Z5309 u48 48),Z1289,Z1289⟩,⟨Z2149,Z5844,Z2149,Z2149⟩,⟨Z3351,Z6986,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4822 u48 48) u72 72) u90 90),(R Z7788 u108 108),(R u65 Z449 65)⟩,⟨Z1504,(R Z5540 u90 90),Z1504,Z1504⟩,⟨Z2381,Z6347,Z2381,Z2381⟩,⟨Z3632,Z7119,Z3632,Z3632⟩⟩,⟨⟨Z706,(R Z4903 u72 72),Z706,Z706⟩,⟨Z1822,Z5669,Z1822,Z1822⟩,⟨Z2685,(R (R Z6721 u68 68) u98 98),Z2685,Z2685⟩,⟨Z3814,(R (R Z7360 u98 98) u118 118),Z3814,Z3814⟩⟩,⟨⟨Z970,(R Z5208 u90 90),Z970,Z970⟩,⟨Z2007,(R Z5764 u48 48),Z2007,Z2007⟩,⟨(R Z3015 u90 90),(R (R Z6845 u68 68) u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R Z4316 u90 90),(R Z7616 u118 118),(R Z4316 u90 90),(R Z4316 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4724,Z7727,(R u65 Z226 65)⟩,⟨Z1364,Z5451,Z1364,Z1364⟩,⟨Z2189,(R Z5864 u48 48),Z2189,Z2189⟩,⟨Z3418,(R Z7004 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z500 76),(R Z4849 u72 72),Z7816,(R u76 Z500 76)⟩,⟨(R Z1549 u90 90),(R (R Z5568 u48 48) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z6543 u98 98),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3668,(R Z7136 u98 98),Z3668,Z3668⟩⟩,⟨⟨Z723,(R Z5104 u90 90),Z723,Z723⟩,⟨Z1838,Z5710,Z1838,Z1838⟩,⟨(R u113 Z2745 113),(R (R Z6746 u68 68) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3862,(R Z7421 u118 118),Z3862,Z3862⟩⟩,⟨⟨(R Z1044 u22 22),(R (R Z5231 u48 48) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2046,(R Z5784 u48 48),Z2046,Z2046⟩,⟨Z3112,(R (R Z6869 u68 68) u108 108),Z3112,Z3112⟩,⟨(R Z4420 u90 90),Z7639,(R Z4420 u90 90),(R Z4420 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4540 u48 48),(R Z7671 u118 118),(R u1 Z18 1)⟩,⟨(R u24 Z1187 24),Z5263,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2107,(R Z5806 u102 102),Z2107,Z2107⟩,⟨(R (R Z3228 u118 118) u125 125),Z6921,(R (R Z3228 u118 118) u125 125),(R (R Z3228 u118 118) u125 125)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4775 u72 72) u102 102),(R (R Z7749 u98 98) u108 108),(R u15 Z308 15)⟩,⟨Z1412,Z5496,Z1412,Z1412⟩,⟨Z2318,Z6055,Z2318,Z2318⟩,⟨Z3546,(R Z7027 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R (R Z4872 u48 48) u72 72) u102 102),(R Z7847 u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1733,Z5610,Z1733,Z1733⟩,⟨(R u49 Z2542 49),(R Z6621 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3726,(R Z7168 u118 118),Z3726,Z3726⟩⟩,⟨⟨(R u79 Z787 79),Z5145,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1919 u102 102),Z5735,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u24 Z2878 24),(R Z6809 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨(R Z4024 u72 72),Z7567,(R Z4024 u72 72),(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4616 u102 102),(R Z7690 u98 98),(R u1 Z40 1)⟩,⟨Z1248,Z5289,Z1248,Z1248⟩,⟨Z2137,Z5825,Z2137,Z2137⟩,⟨(R u128 (R u127 Z3299 127) 128),Z6973,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨Z406,(R Z4810 u72 72),(R Z7765 u98 98),Z406⟩,⟨Z1470,(R Z5525 u90 90),Z1470,Z1470⟩,⟨Z2357,(R Z6151 u108 108),Z2357,Z2357⟩,⟨Z3593,Z7081,Z3593,Z3593⟩⟩,⟨⟨Z688,(R Z4889 u72 72),Z688,Z688⟩,⟨Z1800,Z5652,Z1800,Z1800⟩,⟨(R u113 Z2636 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3765,(R Z7343 u98 98),Z3765,Z3765⟩⟩,⟨⟨Z949,Z5169,Z949,Z949⟩,⟨Z1938,Z5752,Z1938,Z1938⟩,⟨Z2984,(R Z6833 u68 68),Z2984,Z2984⟩,⟨Z4180,(R (R Z7592 u98 98) u108 108),Z4180,Z4180⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4680 u48 48),(R Z7710 u118 118),(R Z162 u12 12)⟩,⟨Z1295,(R Z5418 u90 90),Z1295,Z1295⟩,⟨Z2153,Z5850,Z2153,Z2153⟩,⟨Z3357,(R Z6990 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z4827 u72 72),Z7795,Z459⟩,⟨Z1512,(R Z5545 u90 90),Z1512,Z1512⟩,⟨Z2390,(R Z6443 u118 118),Z2390,Z2390⟩,⟨Z3639,Z7124,Z3639,Z3639⟩⟩,⟨⟨Z710,Z5061,Z710,Z710⟩,⟨Z1826,(R Z5677 u102 102),Z1826,Z1826⟩,⟨Z2692,(R Z6727 u68 68),Z2692,Z2692⟩,⟨Z3827,Z7374,Z3827,Z3827⟩⟩,⟨⟨Z978,(R Z5218 u48 48),Z978,Z978⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z5770 u48 48),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u63 Z3025 63),(R (R Z6851 u68 68) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4348,(R (R Z7625 u108 108) u118 118),Z4348,Z4348⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4754 u72 72) u90 90),Z7731,(R u65 Z237 65)⟩,⟨Z1375,Z5457,Z1375,Z1375⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z5870 u48 48),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨Z3456,Z7010,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4853 u72 72),(R Z7826 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1606,(R Z5574 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2514 49),(R Z6557 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3682,(R Z7143 u118 118),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5111 u48 48) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5714,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2765,(R Z6768 u68 68),Z2765,Z2765⟩,⟨Z3873,(R Z7434 u98 98),Z3873,Z3873⟩⟩,⟨⟨(R u86 Z1052 86),Z5237,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2053,Z5788,Z2053,Z2053⟩,⟨(R u63 Z3128 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4460,(R Z7643 u98 98),Z4460,Z4460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4560,Z7677,(R u65 Z23 65)⟩,⟨(R u24 Z1191 24),Z5267,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2112,(R (R Z5811 u48 48) u102 102),Z2112,Z2112⟩,⟨(R u63 Z3241 63),Z6929,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4781 u72 72),(R Z7753 u98 98),(R u79 Z341 79)⟩,⟨(R u76 Z1428 76),(R Z5505 u48 48),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2330,Z6075,Z2330,Z2330⟩,⟨Z3557,Z7031,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z634 15),(R Z4876 u72 72),(R Z7851 u118 118),(R u15 Z634 15)⟩,⟨Z1737,(R Z5618 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2547 49),(R Z6635 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3733,Z7296,Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5150,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1925,(R Z5739 u48 48),Z1925,Z1925⟩,⟨Z2912,(R Z6817 u68 68),Z2912,Z2912⟩,⟨(R Z4048 u72 72),Z7577,(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4636 u48 48),(R Z7694 u98 98),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1273,Z5296,Z1273,Z1273⟩,⟨Z2141,(R Z5832 u48 48),Z2141,Z2141⟩,⟨Z3318,(R Z6977 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4814 u72 72) u90 90),(R Z7771 u108 108),(R u1 Z415 1)⟩,⟨(R Z1494 u95 95),(R Z5532 u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2367,(R Z6255 u98 98),Z2367,Z2367⟩,⟨Z3613,(R Z7102 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z694,(R Z4893 u72 72),Z694,Z694⟩,⟨Z1813,Z5658,Z1813,Z1813⟩,⟨Z2665,Z6699,Z2665,Z2665⟩,⟨Z3793,Z7349,Z3793,Z3793⟩⟩,⟨⟨Z953,Z5175,Z953,Z953⟩,⟨Z1942,(R Z5756 u102 102),Z1942,Z1942⟩,⟨Z2994,(R (R Z6837 u68 68) u118 118),Z2994,Z2994⟩,⟨(R Z4200 u90 90),(R Z7596 u98 98),(R Z4200 u90 90),(R Z4200 u90 90)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4693 u48 48),(R Z7716 u118 118),(R Z166 u12 12)⟩,⟨Z1304,(R Z5428 u90 90),Z1304,Z1304⟩,⟨Z2168,Z5855,Z2168,Z2168⟩,⟨Z3375,(R Z6994 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R Z483 u12 12),(R Z4835 u72 72),(R Z7806 u118 118),(R Z483 u12 12)⟩,⟨(R Z1522 u22 22),(R (R Z5551 u90 90) u102 102),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2398 u102 102),Z6483,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3645,(R Z7128 u98 98),Z3645,Z3645⟩⟩,⟨⟨Z715,Z5071,Z715,Z715⟩,⟨Z1830,Z5692,Z1830,Z1830⟩,⟨Z2696,(R Z6735 u68 68),Z2696,Z2696⟩,⟨Z3842,(R Z7389 u108 108),Z3842,Z3842⟩⟩,⟨⟨(R u24 Z989 24),(R Z5222 u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2031,Z5774,Z2031,Z2031⟩,⟨Z3086,(R Z6856 u68 68),Z3086,Z3086⟩,⟨(R Z4376 u90 90),Z7631,(R Z4376 u90 90),(R Z4376 u90 90)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4759 u72 72) u102 102),(R (R Z7736 u98 98) u108 108),Z247⟩,⟨(R (R Z1392 u95 95) u123 123),Z5461,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z5991 u68 68) u98 98),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3467,(R Z7014 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z550 79),(R Z4857 u72 72),(R Z7832 u118 118),(R u79 Z550 79)⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R Z5582 u48 48) u90 90),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u49 Z2524 49),Z6571,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3690,Z7151,Z3690,Z3690⟩⟩,⟨⟨(R u79 Z742 79),Z5127,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z5718 u102 102),Z1871,Z1871⟩,⟨(R Z2776 u22 22),(R (R Z6774 u68 68) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3879,(R (R Z7448 u98 98) u108 108),Z3879,Z3879⟩⟩,⟨⟨(R Z1075 u81 81),Z5247,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2073,(R (R Z5792 u48 48) u102 102),Z2073,Z2073⟩,⟨Z3195,(R (R Z6879 u68 68) u118 118),Z3195,Z3195⟩,⟨Z4476,(R (R Z7647 u98 98) u108 108),Z4476,Z4476⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4576 u48 48),(R Z7681 u108 108),(R u65 Z28 65)⟩,⟨(R u24 Z1201 24),(R Z5273 u48 48),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2122,(R Z5815 u102 102),Z2122,Z2122⟩,⟨(R u128 (R u127 Z3291 127) 128),Z6943,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4800 u72 72),(R (R Z7757 u98 98) u118 118),(R Z349 u72 72)⟩,⟨(R u76 Z1439 76),(R Z5511 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6091,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3569,(R Z7036 u118 118),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z648 79),(R Z4880 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1787,(R Z5628 u48 48),Z1787,Z1787⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6651,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3739,Z7321,Z3739,Z3739⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z5156,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z1930,(R Z5743 u48 48),Z1930,Z1930⟩,⟨(R u113 Z2946 113),(R Z6822 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4152,(R Z7583 u108 108),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4652,Z7698,(R u1 Z92 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5303 u48 48),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2145,Z5836,Z2145,Z2145⟩,⟨Z3324,(R Z6982 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4818 u72 72) u90 90),(R Z7780 u118 118),(R u65 Z440 65)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5536 u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2375,Z6291,Z2375,Z2375⟩,⟨Z3617,(R Z7108 u98 98),Z3617,Z3617⟩⟩,⟨⟨Z702,(R (R Z4899 u48 48) u72 72),Z702,Z702⟩,⟨Z1818,Z5662,Z1818,Z1818⟩,⟨Z2673,(R Z6713 u68 68),Z2673,Z2673⟩,⟨Z3800,(R Z7354 u98 98),Z3800,Z3800⟩⟩,⟨⟨(R Z965 u81 81),(R Z5187 u48 48),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1977,(R Z5760 u102 102),Z1977,Z1977⟩,⟨Z3008,(R (R Z6841 u68 68) u98 98),Z3008,Z3008⟩,⟨Z4232,Z7609,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4708,(R Z7723 u108 108),(R u1 Z201 1)⟩,⟨(R Z1314 u18 18),Z5440,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5859 u48 48),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3395,(R Z6998 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4840 u72 72) u102 102),(R Z7811 u108 108),(R u76 Z489 76)⟩,⟨(R u86 Z1535 86),(R (R Z5558 u90 90) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6519,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3661,(R (R Z7132 u98 98) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z719,(R Z5098 u48 48),Z719,Z719⟩,⟨Z1834,(R Z5702 u48 48),Z1834,Z1834⟩,⟨Z2700,(R Z6741 u68 68),Z2700,Z2700⟩,⟨Z3858,Z7396,Z3858,Z3858⟩⟩,⟨⟨Z1005,(R (R Z5226 u90 90) u102 102),Z1005,Z1005⟩,⟨Z2037,(R Z5779 u48 48),Z2037,Z2037⟩,⟨(R Z3094 u64 64),(R (R Z6864 u68 68) u108 108),(R Z3094 u64 64),(R Z3094 u64 64)⟩,⟨(R Z4396 u90 90),Z7635,(R Z4396 u90 90),(R Z4396 u90 90)⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4765 u72 72),(R Z7740 u98 98),(R Z268 u22 22)⟩,⟨Z1396,(R Z5469 u48 48),Z1396,Z1396⟩,⟨Z2256,(R Z6007 u68 68),Z2256,Z2256⟩,⟨Z3503,Z7018,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z557 79),(R Z4862 u72 72),Z7839,(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5598,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z6591,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3697,(R Z7158 u108 108),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z748 79),Z5135,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z5722 u102 102),Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R Z6778 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3886,(R Z7456 u108 108),Z3886,Z3886⟩⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5251,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5797 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R Z3199 u64 64),(R (R Z6883 u68 68) u118 118),(R Z3199 u64 64),(R Z3199 u64 64)⟩,⟨Z4496,(R Z7651 u98 98),Z4496,Z4496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4524,(R Z7665 u118 118),(R u1 Z8 1)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z5259 u102 102),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2086,(R (R Z5803 u48 48) u102 102),Z2086,Z2086⟩,⟨(R u128 Z3216 128),Z6898,(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4772 u72 72),(R Z7745 u98 98),(R u86 Z281 86)⟩,⟨Z1405,(R Z5490 u48 48),Z1405,Z1405⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z6027 u68 68),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3524,Z7024,Z3524,Z3524⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4867 u72 72),(R (R Z7844 u108 108) u118 118),(R (R u76 Z614 76) u108 108)⟩,⟨Z1723,Z5606,Z1723,Z1723⟩,⟨(R u113 Z2537 113),(R Z6611 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3716,(R (R Z7165 u108 108) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z761 15),Z5141,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1913,Z5729,Z1913,Z1913⟩,⟨Z2871,(R (R Z6791 u68 68) u118 118),Z2871,Z2871⟩,⟨(R Z4008 u72 72),(R (R Z7481 u108 108) u118 118),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4604 u102 102),(R Z7687 u118 118),(R u1 Z36 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5283 u102 102),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2134,Z5822,Z2134,Z2134⟩,⟨(R u128 (R u127 Z3296 127) 128),Z6970,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4806 u72 72),(R (R Z7762 u98 98) u108 108),(R u24 Z370 24)⟩,⟨Z1453,(R Z5521 u90 90),Z1453,Z1453⟩,⟨Z2354,Z6139,Z2354,Z2354⟩,⟨Z3585,Z7071,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z660 79),(R Z4886 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1797,(R Z5647 u48 48),Z1797,Z1797⟩,⟨(R u49 Z2610 49),Z6671,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3747,(R Z7338 u108 108),Z3747,Z3747⟩⟩,⟨⟨Z941,Z5166,Z941,Z941⟩,⟨Z1935,(R Z5749 u48 48),Z1935,Z1935⟩,⟨Z2977,(R Z6830 u68 68),Z2977,Z2977⟩,⟨Z4172,(R Z7589 u98 98),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4668,(R Z7707 u108 108),(R u65 Z129 65)⟩,⟨Z1291,Z5310,Z1291,Z1291⟩,⟨Z2150,(R Z5847 u48 48),Z2150,Z2150⟩,⟨Z3352,(R Z6987 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4823 u72 72) u90 90),(R (R Z7789 u108 108) u118 118),(R u65 Z450 65)⟩,⟨Z1506,(R Z5541 u90 90),Z1506,Z1506⟩,⟨Z2384,(R Z6411 u98 98),Z2384,Z2384⟩,⟨Z3633,Z7120,Z3633,Z3633⟩⟩,⟨⟨Z707,Z5058,Z707,Z707⟩,⟨Z1823,Z5671,Z1823,Z1823⟩,⟨Z2687,(R Z6723 u68 68),Z2687,Z2687⟩,⟨Z3816,(R Z7365 u108 108),Z3816,Z3816⟩⟩,⟨⟨(R u24 Z975 24),Z5211,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2010,Z5765,Z2010,Z2010⟩,⟨(R Z3016 u90 90),(R (R (R Z6846 u68 68) u98 98) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨Z4328,Z7617,Z4328,Z4328⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4732,(R Z7728 u118 118),(R u65 Z227 65)⟩,⟨Z1366,Z5454,Z1366,Z1366⟩,⟨Z2191,(R Z5865 u48 48),Z2191,Z2191⟩,⟨Z3420,Z7006,Z3420,Z3420⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4850 u72 72) u102 102),(R Z7817 u118 118),(R Z510 u90 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5569 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6547 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3670,Z7138,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z726 15),(R Z5105 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1850,Z5711,Z1850,Z1850⟩,⟨(R (R (R Z2750 u118 118) u119 119) u125 125),(R Z6747 u68 68),(R (R (R Z2750 u118 118) u119 119) u125 125),(R (R (R Z2750 u118 118) u119 119) u125 125)⟩,⟨Z3864,Z7422,Z3864,Z3864⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5232 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2049,(R Z5785 u48 48),Z2049,Z2049⟩,⟨(R u128 Z3115 128),(R (R Z6872 u68 68) u118 118),(R u128 Z3115 128),(R u128 Z3115 128)⟩,⟨Z4424,Z7640,Z4424,Z4424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4544,Z7672,(R u65 Z19 65)⟩,⟨(R u24 Z1188 24),(R Z5264 u48 48),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2108,(R (R Z5807 u48 48) u102 102),Z2108,Z2108⟩,⟨(R u63 Z3237 63),(R Z6922 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4777 u72 72),(R Z7750 u98 98),(R u15 Z309 15)⟩,⟨Z1416,Z5500,Z1416,Z1416⟩,⟨Z2319,(R Z6063 u98 98),Z2319,Z2319⟩,⟨Z3547,(R Z7028 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z618,(R (R Z4873 u72 72) u102 102),(R (R Z7848 u108 108) u118 118),Z618⟩,⟨Z1734,(R Z5613 u48 48),Z1734,Z1734⟩,⟨(R u49 Z2543 49),(R Z6623 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3729,Z7169,Z3729,Z3729⟩⟩,⟨⟨(R u79 Z788 79),Z5146,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1920 u102 102),Z5736,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2880 u64 64),(R (R Z6813 u68 68) u108 108),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨(R Z4028 u72 72),(R Z7568 u98 98),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4620 u102 102),(R Z7691 u98 98),(R u1 Z42 1)⟩,⟨Z1259,Z5291,Z1259,Z1259⟩,⟨Z2138,(R Z5828 u48 48),Z2138,Z2138⟩,⟨(R u128 (R u127 Z3300 127) 128),Z6974,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4811 u72 72),(R (R Z7766 u98 98) u118 118),(R u1 Z408 1)⟩,⟨Z1471,(R (R Z5528 u48 48) u90 90),Z1471,Z1471⟩,⟨Z2358,Z6155,Z2358,Z2358⟩,⟨Z3595,(R Z7097 u98 98),Z3595,Z3595⟩⟩,⟨⟨Z689,(R (R Z4890 u48 48) u72 72),Z689,Z689⟩,⟨Z1808,Z5653,Z1808,Z1808⟩,⟨Z2647,(R Z6687 u108 108),Z2647,Z2647⟩,⟨Z3767,Z7344,Z3767,Z3767⟩⟩,⟨⟨Z950,Z5171,Z950,Z950⟩,⟨Z1939,(R Z5753 u102 102),Z1939,Z1939⟩,⟨Z2986,(R (R Z6834 u68 68) u108 108),Z2986,Z2986⟩,⟨Z4184,(R Z7593 u98 98),Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4684,Z7711,(R Z163 u12 12)⟩,⟨Z1298,(R Z5420 u90 90),Z1298,Z1298⟩,⟨Z2154,Z5851,Z2154,Z2154⟩,⟨Z3359,Z6991,Z3359,Z3359⟩⟩,⟨⟨Z478,(R Z4828 u72 72),Z7799,Z478⟩,⟨Z1513,(R (R Z5547 u48 48) u90 90),Z1513,Z1513⟩,⟨Z2393,(R Z6455 u98 98),Z2393,Z2393⟩,⟨Z3641,Z7125,Z3641,Z3641⟩⟩,⟨⟨Z712,Z5062,Z712,Z712⟩,⟨Z1827,(R Z5679 u102 102),Z1827,Z1827⟩,⟨Z2693,(R Z6728 u68 68),Z2693,Z2693⟩,⟨Z3829,(R Z7375 u118 118),Z3829,Z3829⟩⟩,⟨⟨Z980,Z5219,Z980,Z980⟩,⟨(R (R Z2028 u111 111) u119 119),Z5771,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u63 Z3037 63),(R Z6853 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4356 u48 48),(R Z7626 u108 108),(R Z4356 u48 48),(R Z4356 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4756 u72 72),(R Z7732 u118 118),(R u65 Z238 65)⟩,⟨(R Z1388 u95 95),Z5458,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2237 u108 108) u111 111),Z5872,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3458,(R Z7011 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4854 u72 72),(R Z7828 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u24 Z1617 24),(R (R Z5577 u48 48) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2515 49),(R Z6559 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3684,Z7144,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z734 15),(R Z5112 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5715,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2767,(R (R Z6769 u68 68) u98 98),Z2767,Z2767⟩,⟨Z3874,Z7437,Z3874,Z3874⟩⟩,⟨⟨(R u86 Z1053 86),(R Z5238 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2061,(R Z5789 u102 102),Z2061,Z2061⟩,⟨(R u63 Z3140 63),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4464,(R Z7644 u98 98),Z4464,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4564,(R Z7678 u108 108),(R u65 Z24 65)⟩,⟨(R u24 Z1192 24),Z5270,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2113,(R (R Z5812 u48 48) u102 102),Z2113,Z2113⟩,⟨(R u63 Z3242 63),(R Z6930 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4782 u72 72),(R (R Z7754 u98 98) u108 108),(R u79 Z343 79)⟩,⟨Z1429,Z5506,Z1429,Z1429⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨Z3560,(R Z7032 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z645 79),(R Z4877 u72 72),(R Z7852 u118 118),(R u79 Z645 79)⟩,⟨Z1765,(R (R Z5621 u48 48) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6639,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3735,Z7300,Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5152,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1927,Z5740,Z1927,Z1927⟩,⟨(R u49 Z2920 49),(R Z6818 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z4136 u90 90),(R Z7578 u98 98),(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4640,(R (R Z7695 u98 98) u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1274,Z5297,Z1274,Z1274⟩,⟨Z2142,(R Z5833 u48 48),Z2142,Z2142⟩,⟨Z3319,Z6978,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4815 u72 72) u90 90),(R Z7774 u118 118),(R u1 Z426 1)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5533 u90 90) u102 102),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2368,(R Z6275 u108 108),Z2368,Z2368⟩,⟨Z3614,Z7104,Z3614,Z3614⟩⟩,⟨⟨Z695,(R (R Z4894 u48 48) u72 72),Z695,Z695⟩,⟨Z1814,(R Z5659 u48 48),Z1814,Z1814⟩,⟨Z2670,(R Z6703 u118 118),Z2670,Z2670⟩,⟨Z3794,Z7350,Z3794,Z3794⟩⟩,⟨⟨Z960,Z5178,Z960,Z960⟩,⟨Z1943,(R (R Z5757 u48 48) u102 102),Z1943,Z1943⟩,⟨Z2997,(R Z6838 u68 68),Z2997,Z2997⟩,⟨Z4208,(R Z7600 u108 108),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4696 u48 48),Z7717,(R Z167 u12 12)⟩,⟨Z1307,(R Z5430 u90 90),Z1307,Z1307⟩,⟨Z2169,Z5856,Z2169,Z2169⟩,⟨Z3376,(R Z6995 u98 98),Z3376,Z3376⟩⟩,⟨⟨Z484,(R Z4836 u72 72),Z7807,Z484⟩,⟨(R Z1525 u22 22),(R (R Z5552 u90 90) u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2399 u102 102),(R Z6495 u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3647,(R Z7129 u98 98),Z3647,Z3647⟩⟩,⟨⟨Z716,Z5072,Z716,Z716⟩,⟨Z1831,Z5693,Z1831,Z1831⟩,⟨Z2697,(R Z6737 u68 68),Z2697,Z2697⟩,⟨Z3847,(R (R Z7390 u108 108) u118 118),Z3847,Z3847⟩⟩,⟨⟨Z990,(R Z5223 u90 90),Z990,Z990⟩,⟨Z2033,(R Z5775 u48 48),Z2033,Z2033⟩,⟨Z3087,(R (R Z6858 u68 68) u108 108),Z3087,Z3087⟩,⟨(R Z4384 u90 90),(R Z7632 u118 118),(R Z4384 u90 90),(R Z4384 u90 90)⟩⟩⟩,⟨⟨⟨Z249,(R Z4761 u72 72),(R Z7737 u98 98),Z249⟩,⟨(R (R Z1393 u95 95) u123 123),Z5462,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2244,(R Z5995 u68 68),Z2244,Z2244⟩,⟨Z3498,Z7015,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z551 79),(R Z4858 u72 72),(R Z7833 u108 108),(R u79 Z551 79)⟩,⟨Z1659,(R (R Z5583 u48 48) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2525 113),Z6579,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3691,Z7155,Z3691,Z3691⟩⟩,⟨⟨(R u79 Z743 79),Z5128,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R Z5719 u102 102),Z1873,Z1873⟩,⟨(R Z2777 u22 22),(R Z6775 u68 68),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3881,(R Z7450 u98 98),Z3881,Z3881⟩⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z5248,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z2077 u102 102),(R Z5794 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3196,(R Z6880 u68 68),Z3196,Z3196⟩,⟨Z4484,(R Z7648 u98 98),Z4484,Z4484⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4580,Z7682,(R u65 Z30 65)⟩,⟨(R u24 Z1202 24),Z5274,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2125,(R Z5816 u102 102),Z2125,Z2125⟩,⟨(R u128 (R u127 Z3292 127) 128),Z6959,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4801 u72 72),(R Z7758 u98 98),(R u24 Z359 24)⟩,⟨(R u76 Z1440 76),(R Z5514 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6095 u118 118),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3572,Z7057,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z656 79),(R Z4881 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,Z5635,Z1788,Z1788⟩,⟨Z2594,(R Z6655 u108 108),Z2594,Z2594⟩,⟨Z3741,(R Z7322 u98 98),Z3741,Z3741⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5157 u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1931,Z5744,Z1931,Z1931⟩,⟨(R u113 Z2947 113),(R (R Z6824 u68 68) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z4156 u102 102),Z7585,(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4656,(R Z7700 u108 108),(R u1 Z104 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5304,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2146,(R Z5839 u48 48),Z2146,Z2146⟩,⟨Z3325,Z6983,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4819 u72 72) u90 90),Z7781,(R u65 Z441 65)⟩,⟨Z1500,(R Z5537 u90 90),Z1500,Z1500⟩,⟨Z2377,(R Z6311 u98 98),Z2377,Z2377⟩,⟨Z3618,Z7112,Z3618,Z3618⟩⟩,⟨⟨Z703,(R (R Z4900 u48 48) u72 72),Z703,Z703⟩,⟨Z1819,(R Z5663 u102 102),Z1819,Z1819⟩,⟨Z2679,(R Z6715 u68 68),Z2679,Z2679⟩,⟨Z3810,(R Z7355 u98 98),Z3810,Z3810⟩⟩,⟨⟨(R Z966 u81 81),(R Z5189 u48 48),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2001,Z5761,Z2001,Z2001⟩,⟨Z3012,(R (R Z6842 u68 68) u98 98),Z3012,Z3012⟩,⟨(R Z4240 u48 48),Z7611,(R Z4240 u48 48),(R Z4240 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4712 u48 48),(R Z7724 u108 108),(R u1 Z213 1)⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨(R (R Z2184 u98 98) u108 108),Z5860,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3412,(R (R Z6999 u98 98) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z492,(R Z4842 u72 72),(R Z7813 u118 118),Z492⟩,⟨Z1536,(R Z5561 u90 90),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6527 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3663,(R Z7133 u98 98),Z3663,Z3663⟩⟩,⟨⟨Z720,Z5099,Z720,Z720⟩,⟨Z1835,(R Z5704 u48 48),Z1835,Z1835⟩,⟨(R u49 Z2706 49),(R Z6742 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3859,(R Z7397 u118 118),Z3859,Z3859⟩⟩,⟨⟨(R u82 Z1011 82),(R Z5227 u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2040,Z5780,Z2040,Z2040⟩,⟨(R Z3096 u64 64),(R Z6866 u68 68),(R Z3096 u64 64),(R Z3096 u64 64)⟩,⟨(R Z4400 u90 90),Z7636,(R Z4400 u90 90),(R Z4400 u90 90)⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4767 u72 72),(R Z7741 u98 98),(R Z270 u22 22)⟩,⟨Z1398,Z5470,Z1398,Z1398⟩,⟨(R Z2263 u48 48),(R (R Z6011 u68 68) u108 108),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3505,Z7019,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z594 76),(R Z4863 u72 72),(R Z7840 u118 118),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5599 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6595 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3699,Z7159,Z3699,Z3699⟩⟩,⟨⟨(R u79 Z751 79),Z5136,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,(R Z5723 u102 102),Z1896,Z1896⟩,⟨(R u63 Z2823 63),(R Z6782 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨(R Z3980 u72 72),Z7465,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩,⟨⟨Z1129,(R Z5254 u48 48),Z1129,Z1129⟩,⟨(R Z2081 u72 72),(R (R Z5798 u48 48) u102 102),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R Z3200 u64 64),Z6890,(R Z3200 u64 64),(R Z3200 u64 64)⟩,⟨Z4504,(R Z7655 u108 108),Z4504,Z4504⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30322 ok30322)
