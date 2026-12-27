import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s37365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 1098993765584617508) (lf 57349)) (node (lf 1564827) (lf 963862685005807656) (lf 1564827) (lf 1564827)) (node (lf 7181393995) (lf 909832137485139980) (lf 7181393995) (lf 7181393995)) (node (lf 16846250187) (lf 891787497707962376) (lf 16846250187) (lf 16846250187))) (node (node (lf 756683911430455428) (lf 3211625) (lf 8560118010396182773810) (lf 756683911430455428)) (node (lf 102266259726474) (lf 981897974504865836) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327135043605) (lf 115455096930340) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582258228) (lf 7305577262904345001996) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9731956873) (lf 9663873040) (lf 8560280150977884684358) (lf 9731956873)) (node (lf 64325255864341) (lf 963870381587365942) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321755) (lf 990889780932476978) (lf 6510321755) (lf 6510321755)) (node (lf 16980599019) (lf 8117459182130410602508) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 12482723864) (lf 6107389979) (lf 6107389979)) (node (lf 33538661785629) (lf 1004379691844468744) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892547) (lf 990900782491205702) (lf 1892547) (lf 1892547)) (node (lf 1157563659344281824) (lf 8560181044298291658772) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1597587) (lf 3260743) (lf 7305757423382114566186) (lf 1597587)) (node (lf 15100813469) (lf 1116985074618269736) (lf 15100813469) (lf 15100813469)) (node (lf 182525104832524) (lf 122605478903828) (lf 182525104832524) (lf 182525104832524)) (node (lf 7449927727) (lf 828737101985349640) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 3252619) (lf 8117414170323392626744) (lf 11476885643)) (node (lf 11068316684945203691532) (lf 11677368366) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121510330671253) (lf 882810541734133802) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982748884) (lf 1098955282677268492) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161207443) (lf 927820693310373904) (lf 14161207443) (lf 14161207443)) (node (lf 16577388723) (lf 16107044936) (lf 16577388723) (lf 16577388723)) (node (lf 139103322218715) (lf 945860937456959544) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599029) (lf 882786895388770324) (lf 16980599029) (lf 16980599029))) (node (node (lf 33537050976269) (lf 756690502258327580) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 1004403881100640264) (lf 1564855) (lf 1564855)) (node (lf 1876165) (lf 990907379560972370) (lf 1876165) (lf 1876165)) (node (lf 3408145) (lf 1044928579017981988) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 945857082320945200) (lf 10000375941)) (node (lf 15503646889) (lf 102258474123308) (lf 15503646889) (lf 15503646889)) (node (lf 16107962574) (lf 1004411578487455764) (lf 16107962574) (lf 16107962574)) (node (lf 1657386792662138928) (lf 9002839845076273135624) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 86321394720901) (lf 3408255) (lf 9003002001051137835064) (lf 86321394720901)) (node (lf 62125695672337) (lf 102259413696564) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101255893) (lf 105015708942384) (lf 15101255893) (lf 15101255893)) (node (lf 9150697582724241866934) (lf 909804095509233676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670533) (lf 136349106503696) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416630952) (lf 131956025983066) (lf 12416630952) (lf 12416630952)) (node (lf 778331) (lf 1004413780195098684) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 990873288056373268) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 1134992876326256668) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357547602052) (lf 1004423672310235144) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500755017) (lf 1099005867393450088) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473693) (lf 1044932977064558628) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 909835981346619440) (lf 13355901063)) (node (lf 31339370061833) (lf 14227767340) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410953375891) (lf 105015306240036) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 7748542312855034740744) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 13087752250) (lf 9003056046445689634876) (lf 13892722831)) (node (lf 1089973376620322962) (lf 138546787188788) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357961242) (lf 127550328922160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 8117396131735627300876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 1134999473395925016) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 1135026961187029064) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843361) (lf 1004418178778546244) (lf 1843361) (lf 1843361)) (node (lf 2023615) (lf 8560117993903508357140) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 9298140883638609985564) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 76972189679628) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 666607514862911496) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440941) (lf 891820483057057828) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 801734195516145706) (lf 155655)) (node (lf 1826967) (lf 837761894499958824) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 1004418175020449804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517093) (lf 1044909887320260616) (lf 16980517093) (lf 16980517093))) (node (node (lf 1138699) (lf 3285391) (lf 9002857882564526833714) (lf 1138699)) (node (lf 1053944579064422538) (lf 1008922871206674476) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14295916693) (lf 122610311200804) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028083) (lf 9002677717688710758412) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715081) (lf 702640711539064848) (lf 8560235117180634153034) (lf 10805715081)) (node (lf 64324987297813) (lf 9150666024534118629430) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398294557) (lf 1098983324385181746) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 8560199054298754662412) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 14362001432) (lf 14698127515) (lf 14698127515)) (node (lf 11658900734476825231388) (lf 1004384089891045384) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1089999768121016514) (lf 1044943972181205062) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3260675) (lf 8117513229723985657876) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 7305793452179133595690) (lf 1409359877)) (node (lf 352291) (lf 8855392010868080934952) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 81370236190740) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 945830694041813000) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 3449251) (lf 7453367412465659838520) (lf 1155085)) (node (lf 11745452175) (lf 116559910174766) (lf 11745452175) (lf 11745452175)) (node (lf 1761367) (lf 1004411579963850794) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 7231889365801174908940) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 1134986279256424464) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 123159127523406) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766813) (lf 1004423675531460664) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050869) (lf 990873288056274964) (lf 17249050869) (lf 17249050869))) (node (node (lf 85835946946058649289785356) (lf 85765396987932) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 1004410478170505224) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1044957723190165586) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 103358119936036) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 882808885621522480) (lf 1006706695)) (node (lf 100067236446342) (lf 116553870114860) (lf 100067236446342) (lf 100067236446342)) (node (lf 16107962512) (lf 945837291984273428) (lf 16107962512) (lf 16107962512)) (node (lf 16175194345) (lf 8117414143935113560072) (lf 16175194345) (lf 16175194345))) (node (node (lf 85771571798154) (lf 13087408144) (lf 8117450201319434911804) (lf 85771571798154)) (node (lf 11216124826914795094032) (lf 14362001460) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136354475983060) (lf 107758515421232) (lf 136354475983060) (lf 136354475983060)) (node (lf 66528306077753) (lf 1098955282677366796) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558232961156) (lf 1080943082922901520) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475176) (lf 136355548954736) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 1044940129527726140) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 7231925398996240449556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682637) (lf 113260167282716) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834058006599) (lf 1098983321566609416) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 630578717843881992) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 891813885987192868) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 945866977925742640) (lf 22541666230281)) (node (lf 12416524425) (lf 16107044908) (lf 12416524425) (lf 12416524425)) (node (lf 8929206032956583854226) (lf 122607894986788) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 8117513223126915891208) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 14362894422) (lf 8560181070686570725444) (lf 13892706439)) (node (lf 64325255864371) (lf 1080980466318344244) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139083) (lf 860290894866645042) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238713) (lf 7305757406889440149516) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18143619751945) (lf 113254932512792) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010609527555859234970) (lf 8265096221399022469198) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 1044942878508122180) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 7453331363877431509012) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 92363808931880) (lf 221207) (lf 221207)) (node (lf 1035945575395639430) (lf 1004400582834143244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579048063144) (lf 7231790284410349322248) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408175) (lf 1044942872669356068) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 891806189405732906) (lf 1138821)) (node (lf 1318945) (lf 117659019165736) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 1044940126306500620) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16913400042) (lf 6789167505832317108232) (lf 16913400042) (lf 16913400042))) (node (node (lf 5033287691) (lf 3457393) (lf 9002902918560800620594) (lf 5033287691)) (node (lf 33538124898341) (lf 1008923970718318636) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704470319253) (lf 134153237332004) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 828739301008506892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422724115) (lf 756683905725431824) (lf 8560280157574954451026) (lf 3422724115)) (node (lf 11437512784544570728470) (lf 131953878499386) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 6510321749) (lf 882810542673657912) (lf 6510321749) (lf 6510321749)) (node (lf 9298289549712696230074) (lf 8560280119092047478796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 16643981336) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198940) (lf 860280996443275272) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 1099000917913403462) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 9003056024455457079316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 846774590507466800) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 9150566937645734903848) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16040714439) (lf 860288693830090772) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 8117369107938839773192) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946263563) (lf 3219847) (lf 9002893914660080746552) (lf 1946263563)) (node (lf 26941189365801) (lf 136351119769646) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577650899) (lf 945849386612178986) (lf 16577650899) (lf 16577650899)) (node (lf 16712130791) (lf 8117333081340843999244) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 79169669464080) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136297) (lf 119860995244116) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053717661) (lf 1099000916973879352) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549853) (lf 8117333085738890510356) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663780156267462668) (lf 1008892084880769052) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 909832137216704520) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1044956072647655516) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 120952453464100) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 1044938474622779440) (lf 4764917767)) (node (lf 126456052433030) (lf 131948911951916) (lf 126456052433030) (lf 126456052433030)) (node (lf 102158438020456222141603906) (lf 1044940126843371540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974505) (lf 7453367386077380771848) (lf 1974505) (lf 1974505))) (node (node (lf 3154255887) (lf 3490021411) (lf 8560181066288524214332) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 16643981364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16644833494) (lf 122608834625584) (lf 16644833494) (lf 16644833494)) (node (lf 13872528070710259417144) (lf 7748434228663000907788) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910035) (lf 85765396856856) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 963886874261880904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585337444088922204) (lf 891820491177246788) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105567) (lf 8560090972305744085012) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730837) (lf 123155772080156) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834057990151) (lf 666609717040283660) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820840) (lf 7305541231908302716936) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195173) (lf 1098979471933243428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 990907372917112880) (lf 79790579942186610048679940)) (node (lf 127555698237576) (lf 116553870278700) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045651) (lf 107758515421220) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 9003001974662858768392) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 16107044931) (lf 8117513256112264724548) (lf 26939175837705)) (node (lf 29140480991253) (lf 1135030259721961524) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855771) (lf 1004410480989077554) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249018041) (lf 8560136003903971360780) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345598996) (lf 426008) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 8265105231896812109908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 1098986069003329604) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 9002857866071852417044) (lf 8658034785) (lf 8658034785))) (node (node (lf 86441664369572614215221262) (lf 1134999473395957800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259986953) (lf 846753702135431180) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 8559955857719852957704) (lf 1925227) (lf 1925227)) (node (lf 3326257) (lf 1044943972181000228) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 9002812842170206535722) (lf 1204359)) (node (lf 2214797329) (lf 138549740404776) (lf 2214797329) (lf 2214797329)) (node (lf 6241738821) (lf 1098955282677751820) (lf 6241738821) (lf 6241738821)) (node (lf 7584211051) (lf 8117333079141820743688) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476770955) (lf 3178869) (lf 9003001997752602951730) (lf 11476770955)) (node (lf 26941055082509) (lf 1080987063388209196) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416773) (lf 93464864096298) (lf 16443416773) (lf 16443416773)) (node (lf 1135043461982863588) (lf 909804095509135372) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 8855193839290336739344) (lf 10403094675) (lf 10403094675)) (node (lf 12416639127) (lf 14227767368) (lf 12416639127) (lf 12416639127)) (node (lf 68725987057693) (lf 891813887665029176) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619388) (lf 81367081975828) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15944730714125) (lf 981901273039798296) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 860285394489851912) (lf 516155) (lf 516155)) (node (lf 1908965) (lf 1044946171204460618) (lf 1908965) (lf 1908965)) (node (lf 3326217) (lf 846770192460890148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 846777889042399280) (lf 4630814725)) (node (lf 12282355881) (lf 11677319212) (lf 12282355881) (lf 12282355881)) (node (lf 16175079631) (lf 882786897200971796) (lf 16175079631) (lf 16175079631)) (node (lf 1974385) (lf 7305739390291907379208) (lf 1974385) (lf 1974385))) (node (node (lf 3020038157) (lf 3441021) (lf 8117477220718175928376) (lf 3020038157)) (node (lf 62125695688745) (lf 100060390408244) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577650839) (lf 1044928579018416170) (lf 16577650839) (lf 16577650839)) (node (lf 16577880247) (lf 828739301008605196) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840614172431630340) (lf 9664266256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 123159664394326) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135030266232520860) (lf 891817742196850748) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345000124) (lf 882786895388868628) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230805) (lf 85766739230748) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899512325) (lf 945830694914506760) (lf 4899512325) (lf 4899512325)) (node (lf 16577781959) (lf 1098999263142862940) (lf 16577781959) (lf 16577781959)) (node (lf 3473689) (lf 846774590507466788) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 945863679390810160) (lf 13355786375)) (node (lf 57727649128485) (lf 1008906378532012076) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020456222074355730) (lf 1099000914557960212) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 9002893888271801679880) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 1597484) (lf 8560235109484052758588) (lf 5301985295)) (node (lf 102266796662930) (lf 117653516124212) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133398278171) (lf 122609640030256) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554745) (lf 7231952416195958210572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 837761893560287256) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 1117009263874179144) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585337444088922144) (lf 909834883244310596) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056415) (lf 7305739396888977145876) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939732) (lf 954848888547246108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 122604942032908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 8559919828922833928200) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326245) (lf 945859281344233508) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869320014209028) (lf 3260771) (lf 1098999263142838320) (lf 79791760605869320014209028)) (node (lf 90068884478223274941366282) (lf 136347495497772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 122608834625572) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 666609713886167052) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035244966473436872712) (lf 1008922871206674467) (lf 9003002007648207601732) (lf 10035244966473436872712)) (node (lf 33538930286613) (lf 117659958689846) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 1004413779524010034) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 8117450174931155845132) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 131948911951896) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 122608834625599) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 1004413780866187334) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 8117450179329202356244) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564833) (lf 11274715176) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 1004410478438940684) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 801715503818375176) (lf 1925323) (lf 1925323)) (node (lf 3309875) (lf 1044946171204288548) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 1044956066809085988) (lf 90117)) (node (lf 1826971) (lf 1080956277062271016) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 909804096918732812) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 909801896485879816) (lf 16846250155) (lf 16846250155))) (node (node (lf 92368171745412) (lf 3260777) (lf 9002839868166017318962) (lf 92368171745412)) (node (lf 128655344124075) (lf 1008919572671741996) (lf 128655344124075) (lf 128655344124075)) (node (lf 14832804051) (lf 122609640030244) (lf 14832804051) (lf 14832804051)) (node (lf 112434528969722038816768052) (lf 7748299120674179547148) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88520417976457) (lf 954842291477086224) (lf 9003002008747719229510) (lf 88520417976457)) (node (lf 33538661720085) (lf 1008906378532159542) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057755) (lf 1004423675128807474) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 8560181039900245147660) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 589848) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810925) (lf 666607515869544456) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 990900776048754758) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 9002902902068126203924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 873778601320824964) (lf 3293511) (lf 7453331375972059414570) (lf 873778601320824964)) (node (lf 15100813457) (lf 1134999473396187176) (lf 15100813457) (lf 15100813457)) (node (lf 182525104783372) (lf 860280997248581652) (lf 182525104783372) (lf 182525104783372)) (node (lf 7449731119) (lf 846751500763267080) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3375481) (lf 8560136028093227171896) (lf 13624369291)) (node (lf 1433647) (lf 954858784151732270) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 882798991828877354) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 765688905688498188) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 954842291477250064) (lf 12013756563) (lf 12013756563)) (node (lf 16577388695) (lf 16643981384) (lf 16577388695) (lf 16577388695)) (node (lf 123709890977949) (lf 1004418177973239864) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245789) (lf 891794094777729044) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129237020685) (lf 756690502795198492) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 1004406080123928584) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 990907373118521426) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 1098971775351734308) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 990893079265738800) (lf 13221601413)) (node (lf 12282355847) (lf 426028) (lf 12282355847) (lf 12282355847)) (node (lf 15034073232) (lf 909832138022010900) (lf 15034073232) (lf 15034073232)) (node (lf 1657395039200722992) (lf 7231970428395444469768) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 702640716170477700) (lf 3441023) (lf 7305793462074738245692) (lf 702640716170477700)) (node (lf 62125695639569) (lf 954865381221548084) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711868629) (lf 122607894986800) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 945832893065068556) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 138548129792016) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475176) (lf 131956428636256) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 1004418178241675324) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 1044916484390125588) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638229) (lf 100066027552796) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026937276495052932) (lf 1044940126038065160) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500754985) (lf 5460866824533992112136) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522845) (lf 1098976173398310948) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1630343) (lf 3539291) (lf 990900775847247920) (lf 1630343)) (node (lf 57728186064937) (lf 14362001452) (lf 57728186064937) (lf 57728186064937)) (node (lf 8929206034056162730178) (lf 122607492284452) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 8117477194329896861704) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 1597512) (lf 7453376426261984362564) (lf 11745222795)) (node (lf 33538930286643) (lf 981897974504865844) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 134148203995184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018101) (lf 8560117989505461846028) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429905047) (lf 3490021400) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1135030259721961544) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 990899682979577924) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 9002839851673342902292) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 92362466754600) (lf 270359) (lf 270359)) (node (lf 1035945575865442498) (lf 122604942131212) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835899561) (lf 6567707497755597504520) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457325) (lf 909834881834975268) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3277117) (lf 828755793683021866) (lf 155659)) (node (lf 1564815) (lf 11274879016) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 990868890009985036) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573144292) (lf 1098953083654012936) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 2885787659) (lf 3375473) (lf 7453367409167124955186) (lf 2885787659)) (node (lf 26941055131685) (lf 1080980466318344236) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785989) (lf 127556167467044) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 765688905285795852) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 720655664502898824) (lf 7822122127965194256400) (lf 9002956974950468698186) (lf 720655664502898824)) (node (lf 1499191) (lf 12482838586) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 1099000916571226162) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 8117513225325939146764) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 14630469656) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 105012487553032) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 1044957722384859206) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 9002956945263654748180) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 8560172049193664806954) (lf 2483101701)) (node (lf 417827) (lf 9150539916047970631720) (lf 417827) (lf 417827)) (node (lf 13893198023) (lf 122605479002132) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 990866690986606600) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740152582155) (lf 3473785) (lf 7748515317645549535288) (lf 24740152582155)) (node (lf 16040452267) (lf 119858445107246) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 909832139498405930) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 7305676342096147333132) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496403) (lf 95667175669776) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772813337) (lf 131955220676686) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218709) (lf 1044940129259290680) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 1044916484390027284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127537679366701088780) (lf 10469343260) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 891817738707189768) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1098993770618060882) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 107756703318052) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543577607) (lf 3293523) (lf 891816085010481200) (lf 1543577607)) (node (lf 126456052433064) (lf 117653515960364) (lf 126456052433064) (lf 126456052433064)) (node (lf 1728595) (lf 1004418175557320724) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 8560136001704948105224) (lf 1974511) (lf 1974511))) (node (node (lf 85771370446980) (lf 1597464) (lf 8560172059089269456956) (lf 85771370446980)) (node (lf 11216124826914660876304) (lf 14630469684) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15034138836) (lf 122608700391472) (lf 15034138836) (lf 15034138836)) (node (lf 113643749955258445950943288) (lf 6936777489418304241676) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 954848892909928580) (lf 1134986279256653840) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513960) (lf 138554572243056) (lf 16644513960) (lf 16644513960)) (node (lf 1827031) (lf 1098983325056270396) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 7305712375291212873748) (lf 2105595) (lf 2105595))) (node (node (lf 121508719763613) (lf 116558702215196) (lf 121508719763613) (lf 121508719763613)) (node (lf 56630687899719) (lf 1098953083654496264) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129453998121) (lf 6789032397843495747592) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490079) (lf 945857082320945188) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 990902974870536240) (lf 40133852274697)) (node (lf 15637881001) (lf 16643981356) (lf 15637881001) (lf 15637881001)) (node (lf 8929206034056095482002) (lf 105015977410596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 8560235080896750436360) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 14631329882) (lf 9002902928456405270596) (lf 13892968591)) (node (lf 33538661834789) (lf 1135023662652096564) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733373595) (lf 1004406082942500914) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114361) (lf 7453331359479384997900) (lf 16712114361) (lf 16712114361))) (node (node (lf 31337759285257) (lf 116553870049304) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 8265105228598277226574) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 1044942872669577284) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 7748479269057321205780) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 927833887449907240) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 860288693293219852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461608) (lf 7305577260705321746440) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211569) (lf 1098986069003108388) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 990885382684278826) (lf 1204357)) (node (lf 2214830105) (lf 123156577386536) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 1044912086343999500) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16913350884) (lf 6936741458422261956616) (lf 16913350884) (lf 16913350884))) (node (node (lf 5033517067) (lf 3482023) (lf 9002920932959310135346) (lf 5033517067)) (node (lf 24741897609229) (lf 1135024762163740716) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804037) (lf 134148203995172) (lf 14832804037) (lf 14832804037)) (node (lf 136905641205973) (lf 846753699786424332) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570207763) (lf 92368640737296) (lf 9003002015344788996178) (lf 5570207763)) (node (lf 12416639155) (lf 136351925076026) (lf 12416639155) (lf 12416639155)) (node (lf 68725987057749) (lf 882806688410271800) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 9003001976861882023948) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 16912449560) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198940) (lf 105012487651336) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 945866978798223434) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 93461709930532) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 882803388063301680) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 9298140890235679752232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165199) (lf 1004403881905946644) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 9002812823478508863496) (lf 16040911023) (lf 16040911023))) (node (node (lf 3020005387) (lf 3375485) (lf 8117459206319666413624) (lf 3020005387)) (node (lf 26941189365777) (lf 138550143057966) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134423) (lf 990885382885965866) (lf 14430134423) (lf 14430134423)) (node (lf 16712130775) (lf 8560054939110678544396) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 954842291477315600) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 123159530176596) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520916) (lf 882810542942093372) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549821) (lf 801722100888240148) (lf 16980549821) (lf 16980549821))) (node (node (lf 85837127663781805736230924) (lf 95667980976156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 909801897895477256) (lf 1728707) (lf 1728707)) (node (lf 1908967) (lf 1044956066809110620) (lf 1908967) (lf 1908967)) (node (lf 3375385) (lf 127550328537124) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 1098981670956531760) (lf 9597689991)) (node (lf 1384489) (lf 138546787024940) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 1044916484390510612) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105585) (lf 7748515291257270468616) (lf 2105585) (lf 2105585))) (node (node (lf 5301739535) (lf 4496719916) (lf 8117477222917199183932) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 16912449588) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16644833492) (lf 111057050353712) (lf 16644833492) (lf 16644833492)) (node (lf 13872528070710125199416) (lf 8117369110137863028748) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1677910023) (lf 10469212184) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 981901273039798344) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401457348640) (lf 891820484734795844) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105535) (lf 9002812830075578630164) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 131951865233436) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687883271) (lf 1004384090159480844) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807456308923179341512744) (lf 7453115184498247565320) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 882808885621522468) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 1044950569250865200) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 119852807815212) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 122608700391460) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 9003056017858387312648) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035172900632860393480) (lf 16107724912) (lf 8560235113882099269700) (lf 10035172900632860393480)) (node (lf 64324987412517) (lf 12214403126) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407790235) (lf 891817741525762098) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712016057) (lf 9002857861673805905932) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330428896601853558792) (lf 4832264216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 8265123246295321624660) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1099000917779185732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 7305793440084505690132) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319067) (lf 95668786282536) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 1004406080392364044) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 9002677715489687502856) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 1098987168514752548) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 6936804527508742930474) (lf 1597575)) (node (lf 6509830169) (lf 954855485617012776) (lf 6509830169) (lf 6509830169)) (node (lf 5033730061) (lf 1099000914021089292) (lf 5033730061) (lf 5033730061)) (node (lf 7584211047) (lf 8560054936911655288840) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 3277173) (lf 9003056040948131495986) (lf 13624254603)) (node (lf 33538393350157) (lf 1117015860944044076) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295802005) (lf 860285396771553322) (lf 14295802005) (lf 14295802005)) (node (lf 1135043461982863572) (lf 945832893064970252) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013707411) (lf 79168327221264) (lf 12013707411) (lf 12013707411)) (node (lf 16577405111) (lf 14362001480) (lf 16577405111) (lf 16577405111)) (node (lf 8389369941) (lf 1004411580903374904) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 801722100888141844) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025429) (lf 1008922871206674456) (lf 33537051025429) (lf 33537051025429)) (node (lf 516151) (lf 1004400582565707784) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1044957722653294666) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 882798990016725028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 882806686598234160) (lf 9463472261)) (node (lf 11745435783) (lf 95662343831596) (lf 11745435783) (lf 11745435783)) (node (lf 15101190289) (lf 1004410478975811604) (lf 15101190289) (lf 15101190289)) (node (lf 62129856913457) (lf 7748461248061741924360) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3020136461) (lf 3506557) (lf 8117513249515194957880) (lf 3020136461)) (node (lf 62125695688721) (lf 954863182198259764) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 1098971775352168490) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 846753699786522636) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371454885892) (lf 116557896908816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279021593) (lf 131955757547606) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232471708) (lf 891816086688284732) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056887) (lf 891794094777827348) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186381) (lf 981870486713958428) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681115941660810297348) (lf 1004418174752014344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2023655) (lf 1099000919389798492) (lf 2023655) (lf 2023655)) (node (lf 3490073) (lf 882803388063301668) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1171591) (lf 3359067) (lf 990899676335603760) (lf 1171591)) (node (lf 31338833158153) (lf 12482723884) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410953392339) (lf 105014769303588) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 7453376393276635529224) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 13087653934) (lf 9002956967253887303740) (lf 9731956875)) (node (lf 133053390700723) (lf 119852807815220) (lf 133053390700723) (lf 133053390700723)) (node (lf 67626206978123) (lf 120952655151152) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130793) (lf 7305739392490930634764) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159251) (lf 11274616856) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 1135023662652096584) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843421) (lf 1004413780731969604) (lf 1843421) (lf 1843421)) (node (lf 2056383) (lf 7453313349478921994260) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939724) (lf 1008892084880998428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821732469624815622) (lf 860280996711710732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 9002641686692668473352) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 990895278289027108) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92918464454791) (lf 3309923) (lf 1099005860212703280) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 138546787188780) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045637) (lf 111063492804644) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 6789068428839538032652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035244966473436856328) (lf 702640708586242064) (lf 9003056050843736145988) (lf 10035244966473436856328)) (node (lf 64325524332597) (lf 123157516910646) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029609626) (lf 945860937054306354) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 8560172032700990390284) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 12214255640) (lf 1946378251) (lf 1946378251)) (node (lf 33539064438813) (lf 122610311200831) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 945864786217418822) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 8560172037099036901396) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 92363808997416) (lf 1826977) (lf 1826977)) (node (lf 6107553867) (lf 891817738975625228) (lf 6107553867) (lf 6107553867)) (node (lf 1925291) (lf 828737101985251336) (lf 1925291) (lf 1925291)) (node (lf 3326259) (lf 1098989367538040868) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 1098999263142838308) (lf 155653)) (node (lf 1237135) (lf 100066832859176) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 1004413776973873164) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 945830694041714696) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368641532038) (lf 3309929) (lf 7231970451485188653106) (lf 92368641532038)) (node (lf 128654538793098) (lf 1117005965339246636) (lf 128654538793098) (lf 128654538793098)) (node (lf 14295916741) (lf 120959097602084) (lf 14295916741) (lf 14295916741)) (node (lf 112434676543674628493180980) (lf 8117234002149041668108) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731940489) (lf 702640710196887568) (lf 9003056051943247773766) (lf 9731940489)) (node (lf 64325524299813) (lf 1116992771199664182) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555816989) (lf 1044940128856637490) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 7748542315054057996300) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 13825064984) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 860268901815189512) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 1004423676470984774) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 7748542319452104507412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3342663) (lf 8117414162626811232298) (lf 1089541)) (node (lf 123156108116112) (lf 7822347321140702724136) (lf 123156108116112) (lf 123156108116112)) (node (lf 1695823) (lf 765693306889125908) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 882780298319101960) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3408249) (lf 9002857885863061717048) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 100067235512366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470204565) (lf 1004410480452206634) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 6789167508031340363788) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 1008885487811002384) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 16912449608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766869) (lf 990896933730746424) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599005) (lf 909808493555646484) (lf 16980599005) (lf 16980599005))) (node (node (lf 51131384569877) (lf 6862945485923151052828) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 882810539452432392) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1004423677276291154) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 97859890708516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 1044936275599491120) (lf 13221666949)) (node (lf 15503646895) (lf 4832264236) (lf 15503646895) (lf 15503646895)) (node (lf 16107815056) (lf 909808494965243924) (lf 16107815056) (lf 16107815056)) (node (lf 13577380161132323209264) (lf 7305757404690416893960) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 702640716170477700) (lf 3506559) (lf 7453367414664683094076) (lf 702640716170477700)) (node (lf 11216124826914795126824) (lf 589876) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711950551) (lf 103360468844592) (lf 16711950551) (lf 16711950551)) (node (lf 66528440393833) (lf 990868890009862156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 954848892909928580) (lf 954842291477479440) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 136354475212896) (lf 16644513974) (lf 16644513974)) (node (lf 778319) (lf 990895278490615868) (lf 778319) (lf 778319)) (node (lf 974959) (lf 1098959680723877908) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 102265050841116) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 1044909887320743944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273269289) (lf 630578717038575624) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359007) (lf 846777889042399268) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1044943972181000240) (lf 1122313)) (node (lf 57727649128457) (lf 14630469676) (lf 57727649128457) (lf 57727649128457)) (node (lf 8043744303020015894674) (lf 105015708942372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 8560199052099731406856) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 13826023502) (lf 7748524331441874059332) (lf 13892706443)) (node (lf 31339638579237) (lf 981901273039798324) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 134155384815664) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 9002839847275296391180) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 963870385950048390) (lf 360472) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 1135043453861691464) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 990899676537126980) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 7231970434992514236436) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 837761893560320040) (lf 270351) (lf 270351)) (node (lf 963883583311200390) (lf 860285394758287372) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803241) (lf 6789068426640514777096) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506477) (lf 945863679390810148) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 846770192460939306) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 113260972589096) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 990868890211549196) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573144292) (lf 765686706665242632) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 5033271307) (lf 3408241) (lf 8117450195821876772914) (lf 5033271307)) (node (lf 33538393350187) (lf 1117009263874179116) (lf 33538393350187) (lf 33538393350187)) (node (lf 134705007206611) (lf 127550328922148) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 76969035464716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 9150287701274697891856) (lf 8560280153176907939914) (lf 1204243)) (node (lf 11437260579666835947542) (lf 116560715481146) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 6241869853) (lf 860290895269298232) (lf 6241869853) (lf 6241869853)) (node (lf 16846250171) (lf 8560235083095773691916) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 15033171992) (lf 14698111123) (lf 14698111123)) (node (lf 12685099164) (lf 74773166325768) (lf 12685099164) (lf 12685099164)) (node (lf 7852597349) (lf 1098987173548294214) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 8560280123490093989908) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 8560181056392919564330) (lf 4630585349)) (node (lf 29140078370853) (lf 9298113868637915480104) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040714443) (lf 801722103908155412) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 1044909887320358920) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957195) (lf 3506553) (lf 8117450199120411656248) (lf 1140957195)) (node (lf 16040452239) (lf 123156980039726) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248573974) (lf 909820589593149482) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 7453250294686092181516) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 819734300642934800) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 136353267253326) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890928797) (lf 1044936275599810616) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050845) (lf 1098959680723779604) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127663781805736280084) (lf 85766739165212) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 891787499385962504) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1098993765584724050) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 108856349163556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 909830483788398640) (lf 4764803079)) (node (lf 126455515512966) (lf 119852807651372) (lf 126455515512966) (lf 126455515512966)) (node (lf 50033618231379) (lf 990873288258060308) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 9002857859474782650376) (lf 16175194345) (lf 16175194345))) (node (node (lf 85771571798148) (lf 13087506460) (lf 9002893916859104002108) (lf 85771571798148)) (node (lf 1466419) (lf 15033172020) (lf 1466419) (lf 1466419)) (node (lf 136354475983060) (lf 108864469516336) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515448) (lf 7231925394598193938444) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558702747780) (lf 756690501989793816) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 954876376337989704) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1098981670956818492) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 7748434233061047418900) (lf 2105591) (lf 2105591))) (node (node (lf 103914386137229) (lf 117658213859356) (lf 103914386137229) (lf 103914386137229)) (node (lf 47833655336967) (lf 1099000913752653832) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500509225) (lf 6936606350433440595976) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522847) (lf 990893079265738788) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 1044946171204288560) (lf 40134926016521)) (node (lf 15637749897) (lf 16912449580) (lf 15637749897) (lf 15637749897)) (node (lf 1744981) (lf 122608163455012) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 9002956938666584981512) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 15033983072) (lf 8117477227315245695044) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 1008926169741606964) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855819) (lf 882810542271004722) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 7748479264659274694668) (lf 17249018089) (lf 17249018089))) (node (node (lf 84626873552489231146975240) (lf 138546786959384) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 8265123242996786741326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843843) (lf 1044957722250641476) (lf 843843) (lf 843843)) (node (lf 8658067553) (lf 8117414150532183326740) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 963862685005742120) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 1004403881369075724) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425576) (lf 7453151213295266594824) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244337) (lf 909835981346619428) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1044928579018031146) (lf 1597573)) (node (lf 2214830097) (lf 131952670539816) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 1044957718492545036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16913400036) (lf 7231889363602151653384) (lf 16913400036) (lf 16913400036))) (node (node (lf 9597722763) (lf 3506545) (lf 9002956961756329164850) (lf 9597722763)) (node (lf 33538124898317) (lf 1008926169741606956) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443482325) (lf 134155384815652) (lf 16443482325) (lf 16443482325)) (node (lf 139104664461525) (lf 882782497342259212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 756683907067609104) (lf 9003056058540317540434) (lf 5570453523)) (node (lf 101717107957911) (lf 138550948364346) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 1004410481391730744) (lf 8389402717) (lf 8389402717)) (node (lf 68727329235005) (lf 9003056020057410568204) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043618171440365453450) (lf 116553870278680) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551150198940) (lf 74773166424072) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 990902975072010314) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 801734195516096548) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 1044932977064558640) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 9298239969427482083368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040714383) (lf 1004406080929234964) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 6936804508817045258248) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 3391869) (lf 8560181064089500958776) (lf 24740957921293)) (node (lf 62125695688749) (lf 1135002771931070510) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577650887) (lf 1004423674591936554) (lf 16577650887) (lf 16577650887)) (node (lf 16712130743) (lf 9002776796880513089548) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 100065222246416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638497305) (lf 131955623329876) (lf 31339638497305) (lf 31339638497305)) (node (lf 1008927827197329564) (lf 882808887433527356) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104664395965) (lf 828743699055116308) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86322065875085) (lf 819740897712701468) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1004413776705437704) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1044957723861254236) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 134148203610148) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 891820483057057840) (lf 10134560903)) (node (lf 31339370061861) (lf 12214255660) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438002440724053245970) (lf 1044957719029415956) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 8117450172732132589576) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 360483) (lf 9002920938456868274236) (lf 5301723147)) (node (lf 102816619585683) (lf 113254932742196) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 122609103093808) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 9002812825677532119052) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691192343) (lf 92361929850904) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 1008922871206674504) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 1004411581708681284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 6936804515414115024916) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 136349911810076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768226848834) (lf 105012755988492) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751456828358694338600) (lf 7748263089678137262088) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 891816085010481188) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 1098993765584617520) (lf 79791760605869319544422404)) (node (lf 32438747504683) (lf 123151745351724) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 108864469516324) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 666609713080860684) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035244958226898321416) (lf 16644595832) (lf 9002956971651933814852) (lf 10035244958226898321416)) (node (lf 64324987412501) (lf 113261912113206) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675210) (lf 1004411580500721714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 7305793435686459179020) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598984) (lf 116553870114840) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504365) (lf 9150666041026793046100) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892581) (lf 909835989198389318) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 7453367392674450538516) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 819747494782468136) (lf 1319063) (lf 1319063)) (node (lf 1477237857281687560) (lf 882810539720867852) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1958123) (lf 765686706262540296) (lf 1958123) (lf 1958123)) (node (lf 3227955) (lf 945866977925742628) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 7231952432688632627242) (lf 1204363)) (node (lf 6509830161) (lf 1008898681950765096) (lf 6509830161) (lf 6509830161)) (node (lf 6241738765) (lf 105013292859412) (lf 6241738765) (lf 6241738765)) (node (lf 7584211023) (lf 9002776794681489833992) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 3309941) (lf 7231970454783723536440) (lf 11476787339)) (node (lf 33538124849165) (lf 1135030259721961516) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416725) (lf 860288695306485802) (lf 16443416725) (lf 16443416725)) (node (lf 1117027414004498644) (lf 990868890009763852) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161191059) (lf 9664036880) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 14630469704) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820701) (lf 909828286174543928) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227422780) (lf 828743699055018004) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 18143888187405) (lf 1117015860944044056) (lf 18143888187405) (lf 18143888187405)) (node (lf 516143) (lf 860288693024784392) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 1098989367538212938) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 891806189405683748) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 891813885987192880) (lf 10000343173)) (node (lf 15503581353) (lf 1008901980485435436) (lf 15503581353) (lf 15503581353)) (node (lf 16174932113) (lf 891817739512496148) (lf 16174932113) (lf 16174932113)) (node (lf 70926084153393) (lf 8117396129536604045320) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 9002956965054864048184) (lf 80999653353768227677749252)) (node (lf 26941055115281) (lf 1080963973643681844) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804116164759) (lf 105015306240048) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 882782497342357516) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371656237060) (lf 123154966773776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511308765289616048152) (lf 136353804124246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1826911) (lf 1004411581171810364) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 909808493555744788) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230797) (lf 1008892084880834588) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554259650) (lf 990896930509520904) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892551) (lf 1099005865245966440) (lf 1892551) (lf 1892551)) (node (lf 3522841) (lf 891810587452260388) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 1044942872669356080) (lf 13355835527)) (node (lf 57728185999397) (lf 589868) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361361107) (lf 12818186276) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 8117459179931387346952) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 1597492) (lf 8560280145480326545468) (lf 9731956871)) (node (lf 133053122240658) (lf 123151745351732) (lf 133053122240658) (lf 133053122240658)) (node (lf 51133398212635) (lf 122610311200816) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 7453313345080875483148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642899) (lf 954855485616750616) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 1008923970718318664) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304993) (lf 945863686705791044) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 7748461254658811691028) (lf 2023663) (lf 2023663))) (node (node (lf 8117414155484147122316) (lf 1134992876326420508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 765688908842614796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404841) (lf 666607514057605128) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244331) (lf 1044938474622779428) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92918464454789) (lf 3342691) (lf 6936804531906789441586) (lf 92918464454789)) (node (lf 102816082649227) (lf 954876376337989676) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 111057050353700) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 6936642381429482881036) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 79724190736521) (lf 79167790186512) (lf 8117477228414757322822) (lf 79724190736521)) (node (lf 31339638464533) (lf 131953610063926) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 1004418177570586674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 9002893890470824935436) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 100060390408216) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 860264503768612872) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 945864779774967878) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 9002893894868871446548) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 927833887449972776) (lf 1269911) (lf 1269911)) (node (lf 7181295691) (lf 891789698409218060) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 846751500763168776) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 990907372917112868) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 1099005860212703268) (lf 548869)) (node (lf 1564823) (lf 102265856147496) (lf 1564823) (lf 1564823)) (node (lf 58829979607051) (lf 945832893937762316) (lf 58829979607051) (lf 58829979607051)) (node (lf 16980517099) (lf 990866690986508296) (lf 16980517099) (lf 16980517099))) (node (node (lf 92368641532036) (lf 3342697) (lf 7453331380370105925682) (lf 92368641532036)) (node (lf 128655344099466) (lf 1135020364117164076) (lf 128655344099466) (lf 128655344099466)) (node (lf 16443416787) (lf 120952655151140) (lf 16443416787) (lf 16443416787)) (node (lf 112434676557187076642734132) (lf 8559955859918876213260) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10805715085) (lf 85771570872336) (lf 8117513259410799607882) (lf 10805715085)) (node (lf 64325524299797) (lf 8855401025763917086774) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241869909) (lf 1044957721042681906) (lf 6241869909) (lf 6241869909)) (node (lf 16846315739) (lf 8117477196528920117260) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 14227767320) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 666607518017028104) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 1044943978019749958) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 9002920916466635718676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3375433) (lf 8560136020396645777450) (lf 872488965)) (node (lf 303139) (lf 7896161319033439420456) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 1004396185324437524) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 891787497708060680) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7305793459875714990136) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 11677532206) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9003002017000365523092) (lf 891817740988891178) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 6936741460621285212172) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 1116971880478507024) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 116562057658446) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 990893079467360312) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598973) (lf 945837291111481364) (lf 16980598973) (lf 16980598973))) (node (node (lf 51131384569869) (lf 92369446043676) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 882780300131205128) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1044950569250971730) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 101158828245028) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3227987) (lf 1098979471933243440) (lf 1105927)) (node (lf 15503646855) (lf 113254932578348) (lf 15503646855) (lf 15503646855)) (node (lf 131956429406352) (lf 1004413777510744084) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200673840) (lf 7748479262460251439112) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 79174300680324) (lf 3539327) (lf 7748515319844572790844) (lf 79174300680324)) (node (lf 91882494582086001678942224) (lf 14227767348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711950549) (lf 107764957872176) (lf 16711950549) (lf 16711950549)) (node (lf 70926621122665) (lf 1044912086343614476) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 116558702747794) (lf 1008885487811231760) (lf 116558702747794) (lf 116558702747794)) (node (lf 136351858475176) (lf 138553498501216) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 1004423675799896124) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 6936777493816350752788) (lf 909407) (lf 909407))) (node (node (lf 103914654638221) (lf 10469572636) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 1044957718224109576) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 6272523563778688778248) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 882806686598234148) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852209159) (lf 3375457) (lf 1098987168514752560) (lf 40133852209159)) (node (lf 57728185999369) (lf 15033172012) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929188018558074372242) (lf 101161445556260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 9002920909869565952008) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 14228676692) (lf 8117459212916736180292) (lf 11745222791)) (node (lf 31339638579221) (lf 1008922871206674484) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 860288695843356722) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114409) (lf 7231970430594467725324) (lf 16712114409) (lf 16712114409))) (node (node (lf 13745439023113) (lf 4832198680) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260044443) (lf 8043735292514105196622) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 1004423676336767044) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 7305757411287486660628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 11274649640) (lf 778273) (lf 778273)) (node (lf 1035941177349128326) (lf 801717705861644300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 6936642379230459625480) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 990899676335603748) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 882798990016774186) (lf 1106053)) (node (lf 8191210140627507527822) (lf 116559507521576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 1004423672578670604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16108044516) (lf 6567806576947399835656) (lf 16108044516) (lf 16108044516))) (node (node (lf 2885804043) (lf 3441009) (lf 9002893911361545863218) (lf 2885804043)) (node (lf 26941055131661) (lf 1135023662652096556) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785941) (lf 127558314950692) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 801717702841630732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1812111379) (lf 756683905188560912) (lf 9003056054142271029322) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 123157785346106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1004406083345154104) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 9002956940865608237068) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 16107044888) (lf 12550627467) (lf 12550627467)) (node (lf 16912982202) (lf 122604673597448) (lf 16912982202) (lf 16912982202)) (node (lf 7047258181) (lf 1098987168514957382) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 9003001981259928535060) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 828760191729549360) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 8855419032465845207080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893197967) (lf 1004400583371014164) (lf 13893197967) (lf 13893197967)) (node (lf 16040943791) (lf 1098953083654111240) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888523) (lf 3187075) (lf 8560172056890246201400) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 131953073193006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134471) (lf 1004413778987139114) (lf 14430134471) (lf 14430134471)) (node (lf 16712130803) (lf 7748398199865981878284) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 9664102416) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 117661971955796) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 1098983324787834936) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050813) (lf 765693303735009300) (lf 17249050813) (lf 17249050813))) (node (node (lf 85837127663781805736280076) (lf 954848888547016732) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 1004411577682149384) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1099000918718709842) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 111055640854564) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 990895278289027120) (lf 4764852231)) (node (lf 126456052383878) (lf 123151745187884) (lf 126456052383878) (lf 126456052383878)) (node (lf 50033618214931) (lf 1004423673115541524) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952553) (lf 7305793433487435923464) (lf 17248952553) (lf 17248952553))) (node (node (lf 1171471) (lf 13087604776) (lf 8117459208518689669180) (lf 1171471)) (node (lf 32439284441139) (lf 16107044916) (lf 32439284441139) (lf 32439284441139)) (node (lf 16644751572) (lf 108858027065392) (lf 16644751572) (lf 16644751572)) (node (lf 13872496543863466164280) (lf 7453286323483111211020) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 85764859985944) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 963883575726948424) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 1099000917242314812) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 8117369114535909539860) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 119857237147676) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687948871) (lf 860268902083624972) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205487820872) (lf 7231754255613330292744) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178789) (lf 1044936275599491108) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 1098989367538040880) (lf 40134926082057)) (node (lf 128105521160329) (lf 113254932742188) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995625029) (lf 107764957872164) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 8560280116893024223240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 16107044899) (lf 8560199085085080240196) (lf 1187857)) (node (lf 64325524299827) (lf 1135026961187029044) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410684874907) (lf 882803389875388466) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185273) (lf 8117414146134136815628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330320810210796666888) (lf 11677319192) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227824150619963546) (lf 9298140911126400680014) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843811) (lf 1098986074036666436) (lf 843811) (lf 843811)) (node (lf 8658034801) (lf 8560136008302017871892) (lf 8658034801) (lf 8658034801))) (node (node (lf 778255) (lf 1008898681950535720) (lf 778255) (lf 778255)) (node (lf 40136939708425) (lf 860290892316508172) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621449384) (lf 8117233999950018412552) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3309873) (lf 945864778902454308) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1098971775351783466) (lf 1138823)) (node (lf 6509830173) (lf 136350717116456) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 1098983321835044876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 3539313) (lf 8560280139982768406578) (lf 10403029131)) (node (lf 33538393350181) (lf 1135026961187029036) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832803989) (lf 105014769352746) (lf 14832803989) (lf 14832803989)) (node (lf 9298276040563618513108) (lf 891789696731217932) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 7822176171160722800656) (lf 9003056064037875679324) (lf 10134659219)) (node (lf 135802102669491) (lf 8265069188806141919290) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321693) (lf 891817741928415288) (lf 6510321693) (lf 6510321693)) (node (lf 14020102025499227619420) (lf 765693303332306964) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1286173) (lf 954876376337989656) (lf 1286173) (lf 1286173)) (node (lf 16912982172) (lf 122604673695752) (lf 16912982172) (lf 16912982172)) (node (lf 6778560549) (lf 1004423676739420234) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 828755793682972708) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 1098976173398310960) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 9298275998224501112872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8781650092016033906830) (lf 882810540257738772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 7231952413996934955016) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1946296333) (lf 3416479) (lf 9002902921859335503928) (lf 1946296333)) (node (lf 26941189333009) (lf 12214255668) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430036119) (lf 1044940128319766570) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 801717702841729036) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371656237074) (lf 102264245534736) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524279119913) (lf 136353669906516) (lf 66524279119913) (lf 66524279119913)) (node (lf 9298167940976811344028) (lf 1004410481660166204) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980353213) (lf 846758097833033748) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914386186389) (lf 10469408796) (lf 103914386186389) (lf 103914386186389)) (node (lf 5704851525) (lf 945860934235734024) (lf 5704851525) (lf 5704851525)) (node (lf 1958119) (lf 1098999268176199772) (lf 1958119) (lf 1958119)) (node (lf 3424537) (lf 828760191729549348) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122439) (lf 3490135) (lf 909834881834975280) (lf 1122439)) (node (lf 26940786647049) (lf 963870381587218476) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438020455122562727954) (lf 1098983322371915796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 8560172030501967134728) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 548908) (lf 8117513251714218213436) (lf 5301723143)) (node (lf 133603213631667) (lf 116553870278708) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 115455096930352) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130805) (lf 6936804511016068513804) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838675991) (lf 92362466721816) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 1080980466318344264) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 909834889686761540) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 7231952420594004721684) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 138548935098396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98530627489893313900199942) (lf 76972189581324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487591464) (lf 8117197971152999383048) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309861) (lf 909830483788398628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869320014209030) (lf 3195235) (lf 1044956066809086000) (lf 79791760605869320014209030)) (node (lf 90067113590792198824411146) (lf 131948912115756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734814781461) (lf 108858027065380) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306044981) (lf 6272559594774731063308) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10035244966473436872716) (lf 16913031292) (lf 8560280149878373056580) (lf 10035244966473436872716)) (node (lf 33538930286629) (lf 116560447045686) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191345281055680184474) (lf 909832140035276850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 7453367388276404027404) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345582600) (lf 123151745187864) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064504349) (lf 9298140915524447191126) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 909835982755938374) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 7748515297854340235284) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 837761893560385576) (lf 1319055) (lf 1319055)) (node (lf 1477237857281671176) (lf 882782499154460684) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 2056427) (lf 74770012209160) (lf 2056427) (lf 2056427)) (node (lf 3277107) (lf 990902974870536228) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597579) (lf 3227975) (lf 7231970447087142141994) (lf 1597579)) (node (lf 10805813393) (lf 1080956277062434856) (lf 10805813393) (lf 10805813393)) (node (lf 6241689613) (lf 81370236092436) (lf 6241689613) (lf 6241689613)) (node (lf 7584210991) (lf 801715503818473480) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 3342709) (lf 7305757431078695960632) (lf 13624270987)) (node (lf 11068316686594672508940) (lf 1135043453861691436) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 134705007206597) (lf 860290894329774122) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980628) (lf 1044912086343516172) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013723795) (lf 79169669398544) (lf 12013723795) (lf 12013723795)) (node (lf 12282388631) (lf 15033172040) (lf 12282388631) (lf 12282388631)) (node (lf 8389369885) (lf 1004413779926663224) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025498824769596) (lf 846758097832935444) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 33537319477269) (lf 1117024657037197336) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564859) (lf 828737104602660872) (lf 1564859) (lf 1564859)) (node (lf 2007269) (lf 990907372917112895) (lf 2007269) (lf 2007269)) (node (lf 3375377) (lf 990885382684229668) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 909828284765110320) (lf 13221568645)) (node (lf 12282306695) (lf 100059182432300) (lf 12282306695) (lf 12282306695)) (node (lf 16175079569) (lf 891794096455729172) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723048) (lf 8560117987306438590472) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321394720907) (lf 3383707) (lf 8560280143281303289912) (lf 86321394720907)) (node (lf 62125695672361) (lf 12482723892) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 122607492284464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 891789696731316236) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 131951059927056) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 123159932829786) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 909830485197799484) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 945837291111579668) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730843) (lf 1080949679992504348) (lf 121508719730843) (lf 121508719730843)) (node (lf 116561454579844) (lf 990866691188293640) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908841) (lf 1099005860212703327) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 945853783786012708) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3473755) (lf 1098986069003108400) (lf 1237127)) (node (lf 57727112224777) (lf 13825065004) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410819158163) (lf 6375735332) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 9002902895471056437256) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 13087719478) (lf 9003002003250161090620) (lf 11745239183)) (node (lf 133053390676114) (lf 131948912115764) (lf 133053390676114) (lf 133053390676114)) (node (lf 67626072694859) (lf 127556167467056) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130745) (lf 7748461250260765179916) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159239) (lf 1008898681950502936) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393243) (lf 1008926169741606984) (lf 138001394393243) (lf 138001394393243)) (node (lf 2105569) (lf 945863680263340100) (lf 2105569) (lf 2105569)) (node (lf 2023647) (lf 8117396136133673811988) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615890572) (lf 8265096193911231774748) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 105012756086796) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915945) (lf 6272559592575707807752) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326251) (lf 1098981670956531748) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79174032212100) (lf 3178857) (lf 7231952437086679138354) (lf 79174032212100)) (node (lf 129205167055019) (lf 963883575726948396) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 122609103093796) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389300) (lf 7231790286609372577804) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956877) (lf 79168327057424) (lf 8117513257211776352326) (lf 9731956877)) (node (lf 64325255864357) (lf 136351656640566) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 990896933328093234) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 7453376395475658784780) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 1080963973643681816) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 630578720997998600) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 1004418178912763974) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 8117459186528457113620) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 954855485616848936) (lf 1269903) (lf 1269903)) (node (lf 5302214667) (lf 1004411577950584844) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 882780298319003656) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 1044950569250865188) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p37365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104e1d88412882b0ec420a4469876611a227ec54909f913e62a484f889ef152427b44fb8a9213ea898c3b1226148e61d79238a4130ecc90451838742460a92cc0432291129602284a4a393044416891c90275495e0b8925590d61ede45487b6855f092412785b7055d494e08e814a8f8f1f1c0f85251806e0eea927c13b23b60eea926c0450285215e43888568fff22a43ff524b8d0649261dd88171139491e0889212a48b125c04352438f5e2272920c5bb0b661bd291fc6070c12162291ec191028d48ee3b382ad041d48e603185bd07d548de07380e300450eee1d283baa46b3d0482781a11d8948ce15e82bf127d48c638185290e7148be4c18af3065e282a233c3b308cd43c623c90f0a45b16642f647c3842e21cc0d6880f0f8548ae0c086fd089a1382914c70506d548069008fe51e4211cc7f345598a7e15621e1c03f0785489e2d985ec8c4b189c3128588a44b21ac453c8a9114d488e911895b06662812911c33b066225ea90fd21f244606940d38dc2a44737bc0d08dd6a44316cc2f4521f9bce37340d18e48a43b3e3c87c84772225484e1d280370272476c1dd44678cda119a589d2131321275658989d4a43731646d784771ae5436e7b890db08ee433290cd05f1e8a11dc83a4467824e119a90bceed1cfa11dc7735215876218142c44b13962629aa1b6c39f06d91f7e40687dea427285c1978afea4230474234520fa40e482a906c54b0a8e1332905c057049d48262a4854b08c5481e2dd85b70ecd0b4611582d096270dec58952058766047423352038e0a0db2900d2011e4e11bc794520188fa11dc7fe51a98eee46a28ffc3b308cd47f6442879790ca1e5a8fdc5b304950dbe1cf836ea3f30e7c382836ea3ef061c0ed51f58c0a029414351f38a5e11228f8c7690cea1c6a8f7c58f0ba909de114808b04ed47b6319862f0b1147ae114808b04f547a61f9858f077544e689c91e9156e0ccc56851e9a27225c28f3c229012609ea40bc865102d47960898035061211e48ba916d02711ebe43287ae9093165411388491086222445787d5113208d419d8682a3c71bac1a551e18b3e1ccc34c51df8e6a477624a869aa3b720643d8c80d0f6147667348e7108ea39528ebc57d0afe1c428eac5770af21c4289fc5bd227d474e09981aca3a316642d980cca39f187c3c842a58c3e0e7415d80d10549473645a88b71119472e29f87730aad47263f987a8a38f03343ba87668ddf0ebc2a6854b07d51b7636e86ef0ecd471604982788fe722bc3f951c38b121a2430551c1824e11aa187c39b061d46fe3ca8812a37b0c4c89f51bb813610428dcc54b02ba008c0c1820e8fcf22fc3f351b790d246d645b87be819b1c0437f85888193032400880cca367026c20951b18136105222ec70708ba13e28d7c5990bf2183a437c87110dd46b60209153004546ae1cf870d235318943b351a78a920e7c3878766878301141e051a58d221ce28d1c66d024e0b720efc65d0b121ac434e41dd83ba07cc0ef51a185ea1204088813aa33f164411a519d8466466e03991998fa21e564588794a32f041406251958e0a1d9a8c9c84f117e1eca8c8c25f0465463e3c28810a31b1cdc308518b84b20a2c11951898af615d41f35187844e0c1414882368187030c0da81c1041d46161ad820ea3071afc0b18324a30318e4222517f802e00448bec10500fd45ee32786490ecd45e6335870f05bd45de23c8113027545d62ca8309046d45ce10b81f10aaa1f1445f8866a2e30eac32b811308ad45be09d916d8faa1eb644487aca2d71b543708766a2d3055c35481750da2459e3dd88711159459624e8086829b0e6c0aa86ab06221b443fe88bf1145051e38184f8810f05340098146810b021c0078084a2c7179c8b0c6db0dda1d9a8abc3b122ad457e2d9826b22bb0c648adc05f049d45668a98142a2af18140528412a2ab1c341b551538232045c107515187460aba415c54d0c6a10da411c8651045206e457882a8f0b1e1440d514f903622bc43f4837912620da252c3ad09491f6e45787da905b2074416478b8f162122003c007000222062d583d88f0f1e1c440514d8baa15ac33e47f78f161fda40ec7871039452e1d6849b077d12962d184a4a2930eb42ce83c0894b12941e15147893645161d683c28feb0eb41e047dd8fea22843ee5143823a12240a547a590da185644987a482bb05740b080228c2318542bb861082b7057c0ad8022a2831c0c0c484f8a27f018c127479190da1e444488642a27b046c16e46a180f601f4011469b8d4215e434d513ba2762bfc1948a16a2770cb419b8a04a27344e419c832d12f544e657f832b132144de1548280961b0dd45865135823644ce33182dca17307d40fe81daa15342a4856841b217142a620e841f215144c60c28189082944be3a8874f075e0ec421b512d83ee07fc0ed512b86260d12119c2270465449e2bf82d704a1447e7db9127223d44a67658e9305e63bca893d1271fbe0b948444fb79f6e0bec17182f71f85448689082fb05ee3ed2893c2e905fe3ee2892c8f311920aec46d51239f520bcc818511fa23e3ede89182ef060a3eda891cfd105d6420a890cfa7060a411a88fcfc520fa0bcc852511d80b6017c10743c580860f1288dc0410295446688c911b004e00ac73a511ba23237740188dc2a23300a401780351b89) (ReplayFast.packedGroup 6 0x4c2a98ac33302aa1aac18853138b8e28da988c163097d4c3e10d8174a61b1aa4366530b82aa4c02984c1250242083a983c45b09a1278628a85170a022782982c1db23ee061414353038022005c04153018ee24a2e10d928aa5ff003c00b80caa5fb0e7c0c3820ea55f01ac95752fb85263172806cfa91d760a4c80652d782b24b5a97cc1c322a54bde3a4911ea5eb0264979c5fb05094aae1c592aaa5e3061c90152ef8cc61a72976c52f044247da13ac6fd04e94bae8a692e98f4a03da42fc3e9086d20de28388b7084620dc42f52e78b3e1a62972d22108894b8e0358174a5c3180c14352df8f76200296ec2f31c5d4b6e01e807ea38b109c420886c8fd3060c09f81d6861f0564187474982360b6238dc555238a1c6a187c54307321ab4167830f10061d221a9c46b094d0a961d983b109ed09d613a82a50fd20d4a96cc66323c14b5e356830e8f6b00640a141a98f6a06a2947d28f107d1fa640487e88aaf14642ab52d585b60b64091845ca44303ac91052d386564a32968d15302914a6e1cf929aa59f00f48d28022a59b47142aa52cb807e0efa964c061096e16e41f441afa36a06ba963c11b02914b162bb85830d394b0e429886aa5834a0c1dd52bf81a6225a95ec84f10ce156295dc52709a50b5612182d500454ae60c181850d414ade2ad8e2aa56b03048dc52b38306061401152b18ee61e442aa52af82aa05d23d3c5cb00da19043d380faa55b047c18f82dc907b217441e52ab830e47e2954c183027e0762953c55924aa05da952c49d02914a8e08e848902914a867628ebd08323b0294fc6b70ecd4a761fd8623084d4a6e384836d2533199c3b352978baa4a563c387d0a0d7016403f5057a0d6107c20e9056a0d7416c20d906aa39f1dcc8e78558a5271e0c3e78236a52317ec141487990f24a3e42984ac81f301ac07c528d843a01ac945c55924aa05d2944c043077d1e8e3db87a2a50f06bc8da88690aa54a1611a92838fb22062940c6fd07f6138a93fc70f09f949f61e486ad02b212b2931c76b0a3e05fc37c83fb0e3a498c271527b80ae093293cc5b3049949de2d083bca4eb062427d52738b7a0fa2938c6f909c5498e40688ba8e7b498c321464783261c3c27d46418c8e1cf4320526f81be4542936c1a31e8549ae06f9222a4d306bc8db8554a4cf1c0c27d52658c3a0f2421447b5a36a1ed2931d22b0ab148ee1e483f4a45721bc44a52238c564542910c63522a147a62ce83bca3cb1e2c40a44e18df213828e2c89b10d1470e44d871ca353004c8ff51a580a6015410751a18f1a1f228cfc5990bd121ee0f8887a912f03dc32187a78f4e225a8c5c5932495461e2cc9220a2eb034c07c51739f56164c7da514d8eda2c4e28c8554918f11d479c48c5824e19b416f48b991721edc0ba48c3874648ea061c041018523062cf91c2917f14fc8b948bd8b1a4532424c2ff10910536199814c916f150491548b5805a47a2458c701235122be9118b129153089c8f248a18be64712440c3a71101224e01a917490e316548c34865844e467a430c0372341203e3ba91a4881316448c5422f844e08ba13dc22904f509e6114827887b70ea420443d5874e0f521cdc3a707b50c461cd8310861b0e6c18642a7873a0a9a11ac227046908c61138230846f089c11b42d384560b4a22ac3ab08a90f5e1d383d687b30e9c1ec43dd874e0f72228c3ab08a111661d5845888a70eac22944e38a82138a213c545084d1f1640787c49007203c40147bd901e1ef23d3c80f0f4d07c643881f0907321c441c480d90e221823ddc8710f750036406800c8fe320343f847d9901a1f623ccc80d0f311fee40687fa8f1b21943c6479d90ca1e72425c8651095224644988909083224c42047e391261f8a429c8a910a520a64548828913722dc45a485d916e217241ac8b71069202645b880890ef22fc43b478f917e1e3a42dc8bf10b5213e45f884e907722fc41d4807917e201a3fec8bf0ff92226444889a90172224405480591122012417c8a1105d1fb645087ec8f3722843cd47eb91621faa3e6c8af0f991e0e4578782908722bc4214749918e1d2243ec8c10e9121ee462874890f3230c3a44877917a1d222b9c8790ae521d643b85728f9b21d42b947cb90fa15ca3e4c87b0ae507c63e581f08f8b1f340f847bf8f9207c23c7c7c503e100363c7800c8f1b1e3400647898f1200323c1c7830019155e10b853f0aae21a445b87bf02fa06b445a86fb0e36219c45f880705ea0d42930c045094245121a8c39906a10d4e1cc835289c3150427044ab8a8612aa256c543095910a62a2842888af0eac22b45558a7e15522a8c53f0aa1154e29f8552a47b152491e5229873e48a21e1c3ad0785051e2a48146878b0eb41e25203873e480a908c3b3242146f62de91bca4bf08748e551e78be6479a8ddc3b12375470633691c0a3630ec48d8525d80b246228d9c3b123650f061d683c088bb152422e525b80861fd28a3c59d228d45561cf9154a28314a48a0514b808a452a21bc54d086d13d62a484f4877f0eb41df43bd875a0ef220bc3b1082d10461d88410881f0ec420744638766118a1b8c39f06e10dae1cf836a86d30e7c1b45137813a44da235c3b308d511961d9846487d30ebc1f444bf8a9612fa192c3a106490fae1d783ea87cf0ebc1f343e3875e0f8a1f2c3af07c9)) (q (ReplayFast.packedGroup 6 0x8d43eb8817116a11b49bc8ca726da339e2cf93a707420e8c5608d390e661a7c138857f04952b061cf834f158119f62cf93a719f633cc61e8bab0cfa33343998ce71a7133ee2cf8c51178619f466f873319ce3522679cb9319da094c12e887726da2e72676c3ed275a00e41d2859f044e1d6c10083a1074608d43e787d70fa21e1440b878707764d6423686c30d361a74398857f0caa160c33082510f9a13e4023801700ae0f6420a83fd17612e4e61b8b930e6634cc6638ce7852e290a630c5ab0742097c01583f1046a1f443c385d50d8644e41a28d10972735a49d38d510b3e19f45d2802b05d119f61d083a300ae09442bf849d0d3d0ba62d5859f04be0fc411a87d10f0e174c2ea86390d86182c2c1869885c70e7c9da82e318de33b49dd82eb1ade4d1469942e3a76a4e9c1d08b93191631d463083ed05c6319460b8b8b005a0ba4648865905ea0bbc60e8c6b19ce1c4c39b8c8508f60eec40a888926be19f2673c39f19cd0ba65c993b518c20b8c9b68c6485cf198408e849123fd0b8e1cf82e905ce0b8c6488c1d18d61ccc673c39103a20734642841f17a92e4e1cf8ce719360bac17882e5172633ec1c78cf299ff003c00c814899f71ccc679d36d1a19305e134887697272e4c01c93a71b1a36f46a58c571a5e16ac1f6933f04d22f240269145077611b404381d1039a36dc20f8c169727094c43b825307422e4c1a08d2a9727096412f8b9299374ed49d38d0926ea341464d825304be21dc5cc4c9b993600e4679823299370e7c9bc8c9b05224d146744cf387da167c3eb87d1102e1e1c1dd935908da1b0c34e869b0cc21cc467d846f19fd339e01c93b5274e19c417982ff19ce33cc68283ed267e094c65e93bd0fae1f4440b8787077619e49ac53bd88124de464d533f87424cfa9ddcc6f05e633b29dcc7d10f0e4d62960d2c104694ede026816b00e94ed61cf83a107460b6c16c857f276700641285375873e0e8467993751b194ec608293af8ab611229d6d3a707420e8c2d285ab04a2015c5d553a9805616ac1f8804d0742206440987990fb21e1c03988650466174c2ea82e505821b0c1a28cc0a52f0e7c1d191818c0a029414451458742206440987990fb21e1c03a88650baa0ce436183451a5d33de01582f310c922062d0888098874a542e94c2384a2003c3fa4c01802645125edc57d082522061de88810fe92f3e2c8929710c92e46078829923390d461a891e6910311b49d3839f07420e8c007801100260094022803f0086092412882530afa15fc2d285b305120b844408b911b0e329c61e8c7519e61644149811105e208cc3eb87af0276068c2498d8097230e7c1d18289172231445c28c1d184616441f8804d052608cc3e787d70fa21e143cb878707b201cc2e9842501de46025c8c39f07420b841d1828908da2f3c5c58b9117320a4c08882f1045e1f5c3d7813b0346124c5de4bcf873e0e8417083a305124ea420a8c01083a02345e78bdb07e2124c6d84bdb844e01341d3839f07420b8462187850f060e6c0898111095211ac67d4bcf892632125bec7cf0fae1e0c3d780b1027522061cf83a3051230445e78bfb17ca2df45ea8bdb07e20bc4026841310ca10943e78785110132ae42587d698871e4c3e7807301724cdc11982f10b223412600cc431aea32ac5d88c7b19ee0e9c114829301160134178811127564cda5edcc11179e2fec5f28c0116fa2f545ed83a704560bc4088804d012621949d5c78d0fad4ea63ad8201090a124c27c53a787420e8c9d2c5bd00c609428b6c03505fa05ac8b653a38afa4e8600b8250a73f17e48d8539d80fe4e6e00b80c4a733011425083bea72f167493053958856455a9c9c5ab07a94e46257938f80b20fa29c6c5a307794e2e2ad84caa713195422b538790021eec0b8538589260efa9c1c7d5111219fa24fc49f07794e063308696a6ff0e7c1d081270cda0b829bec5f90c15451e2ad84d28fbb01148a340038006001413d87dd05a54dee4a082b315614d961cf83a326c94de61cf83a325214dde09c92430d054dd633182daa6e7156c29d5371803a05223cdc79b0fa54d2e9a58234a6df166c34e536d87424dae3758344a6d3073c88d53678cc21cc434f536581320a029b1c03f26c316843fa516d827245b4432535f8d860d129aec3f10b5601341cd43c38b460f0a9adc035027245b411a535987da16ac8f75357895e48129aac5b107d14d4e32d811508a94d4608e8148a69f168c24c83c2a69b08dc9a5c683269322243ea533fa67e0d0a9a3c03f0fe94d16399838ea6871984908534193f20cbc4b8533f8ea60e843b083410de94cf6375834290ef0e841d186fb80ae09221ccc3990df621da99dcac506f22c2a941d28304654a663359298a673156c2215337806a08ba99ac5a324b54cce346869523d94cc62fd860aa65f1aa40ab84aca38b087406991c50ab14cb6015825b0b2a0bfc995c0752333466411a532983261c3c27c471b8eda1c6a993c21b00d64a9a992c0db01ba008a991c17d0df60d42990c21d0ab14c7e356815906214c760ab86a90955419683283ef20b94c6e12d8fb2a633165c1dd5317a62e4c647e7825720894c66132825f1f4d4c5e7108e3f04b237ea439c86b10da229c44886d10e8a18fa401c559262a200c43951ad813246b2934c21702fe1414934530b8666) (q (ReplayFast.packedGroup 6 0x3125dbc59919d92e763648682973300ec8be4b9180760414835488180e647f42e9480b85662aba1c4c5ab0ba50b8e02b92da840f0e841d1888105c647ec1368b9d040e0e244058b91007200b45c54b9187420e8c8fd826d274e2e4463a8b8b07de2e641d083a30b66094400b800f0196073c64284191a2231ea5cccb8b041607e40858bd512712e461d083a30b66094400c8047001e47ec129826d274e165c5db82f705ca4ed46749375173232f468483ef17d607345c88be497d712740a54bb78b2e0e841d191fb04a62edc11a4bbd839a032a5dbc7d7102e0e841d185b304a2006400791fb04da2edc9528bc8976f0e841d185b304a2006400793a7176e36341f78bfb07752ede1d083a30b66094400c800f25492e9657983331645202e1c4820707420e8c2d982510032003c9528d6e8713081c5ce880b1ade0e841c4480b87420e8c8fd826d0b66094400c8017008e003c12993a710162e941c48c569763156c0ec4ba58072165c17e82350fae1ebc3cb8bb1177a04e409e81110226065c5db8ba517312ef60b58cf317912ede1cf83a126fe0b843318daa9763165c17e8bb1076e2b025d8c3a107122f225d2cbeb00e203bc062480b874232441c4c6e72271081e5ce83a1074616cc1288017008e003c8fd825304da4e9c1c4880b0b26081c63a8b8b183a0fbc016816b0902329c8df83ba840f164c17f8039046a1f544448ba5040e05ac61e83ef1589081e2c982070ec22e142408bb10ab62ef425f8bb709a2195c3618682977b120c5634ba58b2600e417f82350fae1e5c3d78ba501de01c45c28481027204440898b9926fe2eda5d2c59300720bfc11a87d70f2e1ebc5d28c6517612e9603a8beb07de031461e8197090204f2405cc6f174a331c61b859505fe00ac0b582350fae1e5c03880ef01e2031c5fa4389973a0e841d185b304a2006400791fb04a609b45de8c6f0712125c0a443898b2a2e9401582ff046a1f5440588890fae1e5c6638019002e011c0078c9d071201c407780c68713358c17f8595194234840e68d33052e0e22690c14508da0e840a284891aba195c3418333138532866b18197028a11b42448d5d0cae147c3424c9d9ac616545d2802b05fe08d43ea88890fae1e746638019001e2fd414c80f1193a328405e81970a3e051434284890cae3572650c08b011a328494b8d56993b00640078bfa977b0e841d185b304a2006400b8047001e47ec129826d274e32745fd8593176200b45de83bb199a206407787d9018e2f5468bc2ff04692f5662e80f117a90e2638a8388977b0fbc6c084191a2235d25d8cbbd08322ec4688c5f91a0b1664328860e993b0e841d185b304a2006400791fb04da32740e784970295333601683bb237e01ca64ec20b03f2042c632c55b0ca211225fdc46d02912fae03a807107de33340788bfa973b0e841d185b304a2005c023800f23f6094c135826d274e31946608d11173a345c2cb803907de327411987d70f2e205c0398beb077603bc0628cfb1a5e120423d8c31039e349267dc5b319e7166c3738ced8ca2179a64ec28b26f2327266fc6e7228d1f2641187c899370ccc52a4beb9a2e33045f5804d19f5322e2be861298c30a0c9d1828085c722041718c610b22163c6374c619ad2165c64542e391020b8a628c05704a1305e2be860a9823041496d4bc38c72174a5d5c5f923650ba62cf87310d2d0b8e17482e318de4e9c63a8c9b191527d69a089f485d30b8c9d3875307421d841d182e91786361c6a88d8d074a00e460886c30dea305c5d5825f07e608d43eb87d1102e1e1c45a91ef08da11d424085a51af630f4128811d001e0522608d3a707422b4436483451a2d2f0e6308c9b17860e8489c83451a552f0e64d8dbd276a341432c80390ea61d8436186f5182e2f0c02683ef19da094c11a8cdf0fae1f543cb8817111201cc1dd867f01e211b423d84810e2630446d88c51039e4dca676c3a10681339e2409246996f00e49dc8234994f013403a4c9b87da2b12630c7530ec235a46b78c61174a305c6888b938dea19f63648ad085d30b8c9d383a1074619f401a82e91aa235a463085ab174a21dc02b8253198e094411a857d0afe1f543e8880b0f0e2e4c38987330e6234cc6768d629727167c67942e98cfa00d433882e3274e0e9464d82e91b0e32dc032825f07e608d43eb8817116a4de4236847d194e36045c98ce6996f00d42cf93a707420e8c5d593ad10ee015c1298ccd04a208d42be857f0faa1f444058787196e33ce30586990c721b0c2e84cb78e261ccc3988d3919da3602174c6711936044401a859f07420e8c17483ed07de2f0c43b805704a6337c12882350afe1f5c3ea87af101632dc38987330e6235246d88ced834a0a5c1c44cb78eb6080434f846d092a121c09d8db109f2147c2868aee85d319c464d83a105d232dc676825304ba21dc99e8b9c996f00d42cf83a107462f0c43b805704a6094411a857f0fae205c1dd846d08fa1a7c3988db085d301341748ac126da34aa5c9c6eb0e624772560c03502d6096c995467d8ce20b8c5c98c9b0cfa33cc1f782e915824de465b4ac1873e2b049a28d4899f703c403942e980720e942cf83a104be0ba411a93a90e621f4445a878708da4d6436183450d3a44e43308d2508de3482679c0650ce2326c01c83a505c64e9c6c3825f07e6) (ReplayFast.packedGroup 6 0x195c2d08043007e011400888a90ae61ebc8bb87df050e0d54249921e8ae7165444e8620833b009413c85650b2a49dc23683d3061202bc32b85a1007e00440ce82930ae622a618485950cae068c09d86130f5e1c4c44e86848ae711b42b987df050e0d3416987f3113218820cec0250b2a11b418482270cae00fc44988a90f9e1f5c3ea87f310861ebc444845522ee1a0c0ab819d034615cc168833302ea1ecc3fe931e8ae7124c71843d384f215942ca80af0cae49dc236803f008a009400885730bde0f4c14c8de08ae709e42b28595015e195c93b846d007e011401280110ae62df46f282ff07a70f4c11b4b7d8022011401f80af0ae609e42b285950cae49dc23680250026003c5be823307a71f3c421845709aa10546f684d707a52df612983eb9af615fc6b142798aca165405785a1007e011401280130022003c22581150226378c2b982790f9e08dc119830505fe379c6f28b7d082a0fac994831305b12df62b98595046e0bfc6f283051bce08cc6f683eb083a37ba1f5c253268a377c6f084091be216cc6bd42798226011401f856524ee02bc1f582ff060a379c00881151bc615cc5c48b850016004c22582790e6e1cbc6f7841d1bda105499482df253210b42094279808a00fc6f287db1bc6165411386570b42004c008800f0756112c99e8d631bbe15fc13c87cd0be637b420a849326520c4c96a42798ad209e4151831304a10fae0088045007e044c08a8de30ae6165432b846d004a08dc3ea88890d0a0fac38a83d287d711b432b8595004a0044022803f022604546f18573046e1f5444486850e261a0c2d083eb1bca1b246f8866b8ca2182a1f5c0110026011401f8113022a378c2b9800b1ac600fc0228de708da195c2ca8025046e1f5444486850e261684008800f089615fc335933d1bbe0fac6f6841509264ca427c88b983120e42310c6850e26184a2b9c29d0526379c9af8dde815f49dc01f80450bf202bc0898ded083a0f4e2498dee815f49dc2b285f90b06195c236803f008a0094009800f015e37746f682270b2a02341e987cf0ae617bc17f82dd062637921e9c57d0be20eac42187cd0f06115425483d30c4115ce11b82930bf6377a057d2770bf200fc6fc85650b2a49dc05782f5045617c432b846d004a0eac45c889311521f3c3eb87d50fe6210c3e687af11120b4422a91770d0a1a0c1998573033a1da42d5916891730a4c14c803f0bf63832057c46d007e009470c8e1d0b2a21f445c87d9015e224c14985fb1c2522e670e8595061200fc70c857d0be2195c23685a1004a0eac426889f0f96115434186c30ae616ac1e98b7d112608d414982530bda17ec70d4573801e15f425483e90bf200fc72d841d179102be0128e1d0b2a11b443e8309007e38642f8865707561ec43ec91770272224c11a819d03460a4c057800d02a6383c2b988890f161a1434184570df21da419d88b90e39383e129857d0b4200fc0078e5d1c2217ec6bd8e0e9c2338f49a28e109cbb195c236803f004a003c424845509520f4c1f48bc89c3b00fc2fc8df89c33089c11485fb1be937e67018d69883a199a5e4c4931cb91f7e2498e188ccf124c70345ef8bde0bcc17a8ddc8bdf378c1848df88acb00fc9ba8e671c1601146f9811324ee11b42d080250026004422585f9082a13542b287db1086115c64885710ace1954719887d1c9a4d9c9768e1d23d60d3416f4565a4ee004401f93751cce17e420a84d51c1601146f9811317922f3423685a1004a004c00783ad08961f3c9bf82f106060bf47198e4d1c824bb48bc9367262235a470e8e730aca159c22b884d0fbe47ac2d9834d0b120b64333917b0bde0cfc2f3537f8f5211b49bf813aa6eb00fc93b841d26e935a617e8e41060639341788e3317922f3498882331ce6094c2f786490c9e4a646b4537f83464dd62498e708bdf17ac2f7857f0b5a0b7c1ac86dca5db0a4c70e8b838bf64d7a43ec29d25d9212e09d845710861ea2310c3e91bd5137e42587f887d717cc32b8595044e2e0c5c383ab046e1f3c3ea87db0f9a0fac444827909ae137c34186210d090fae1d5881b10861f341ed8451084a0f3c25483eb1bd5188631087690d4e470c43e536d860a0a7411b53678bf64d149948286a6bf0d5414353458e6e4cf29a0c307034245da99fc70309e94cf62fd8612a65717ec30753118b2208dc11982f105fa094c7198e41062635a42bf824ea5db0c0c0d0916f046d4a962fc8412a52f15f412652478c0a10528eed295046546fe31c917d8ab611028a2c6f10ecd41ae2698dab0ef61d9a6dec533031214ea6dbc5330a7636c60c484fc9b57134c6c6c6b30995361e1aa82de9b0316ac1f8804d07b135ee189824e9aeb16ac1f885d49adf10ec1f34d6985fa0b741898e409ac70c4c16e4d5d909a1ec409c4d578d7e4c426a8c5770aea10ac1f38d4b802e104a6a4c38b25d934e6018802b1b9d328608a82eb05a6328411b4d338082052c695c01d01953496169886106fe1a12690c6510c2133a61cf9344998f00740634cbd8b2a196411a82d119431fcc3e74c9d8dd6477a642c7331909324608a865b08ad32162cf8c7b8bf2184a63ac73118df167c34f4c658b3e4d9a61ec6eb0d3530de37985e68ff70b4c3fd87ca983b1e0c3d44bfb82d60fcc9094bf5802e031a5f5c03b27392f960098bd5803a)))) (q (q (ReplayFast.packedGroup 6 0xe420085770af21fec1dd881110321f343ec94028ff711b423a920918951006610803918b250042a4939f188e0ea42c8822727be152ca0383bb083211b423a8c4f189622a41d991c108ca30d4617810d060a0ff443a87fb0f0e0d3ca0243fd8a92153420083fd15c5501e2a4939f188e0ea42c8822727be204440987cd0f0e17cca02cc271b3716449ef85fb1b362f0c30754038be6309c04c82871b3608d41798305185e0d5461a54018a96152432b86591896377c61747df8d061f7c2e853ff839e151c2a493fd892e14d29fdc1d1010d4fe63339399a7322fe29fbc4871bf112362468df8a7eb48e465453e1a7c20fb46204da9917636a29e5c0310b220a6412c82329b5336a49e593f3892e4ee29f8c11505a546462c89190a7df164411953ed8bf60a1a9f5c48f1c214fa62d593e7a47231e29f2c3ed07754f8e24992bea79736a49e58c46a7c3152c2a683f307ca01645c453cb815207ec10193cb03aa4f8424988a8a7974f2c9f0c41b18754f2e2a38549092614d26d4d3cb1b514f7e2a5854d0b5648e46205367890a4d9a9e5d3cb27af126c9dc53cba796107c9eb53dd8a9615342d592391af14f6e2c783f304be17529ecc7b3109e12b29ebc41d1ab54f562a5854d0b5621ee91c8d5489bb096466544db89ba136c43d53d3807a4f4613493cf80ae020a9e6c54b0a9a48e46c853cb9b2e4ee424d841b1acd4f2602283bea4870a6466e51bb8a9615342d58dc1a47236126dac299199536a6627841d188d366e12c8c2a9adb164401882369923135c6484d0782360b7a647cd4105d6347c67c8313226931562cf8c158e664cf25c2c5490a9a46ea06bc0d7277212545c28db4978f151c2a487310a712e169e28d6d08322e1206bc5470a9615246e093c51ada22ec2c98d9b0832106c6da8c15178e035c29a8533032e073c3898c55006e323c6c58da9076647049048d070caa490a6c5c657179245da5e3d3c51ada22ec6cd84191b6a37042c985470a9611b49e58c55191e120c6d4865727464f146b693c9178e3704016846d0b26227440b83bb07de362a9e5d3c51ada22ec6cd8419092e36d29e4d3c51ada22ec6cd854d0a8e106c60a93c7820a110a9c2c04327094f162a3854d16fb2df422153c3881e15dc9a347898f161e229e0c5470a964efe24984caa77b11b426553bb88da4ee62a393b58a96132a9bfc6f509a1362e9bf8d8aa75b48943684e5d832e39723dfc8530f7d4ea624b920ca74f0cec8b453a397fe1a0a9cec4891c214dfe2a5854d24711bbe02c86ee81af120423a80d718a94dd637a920ca6cf11949048c018af230029afc6eb24194c462a5854d100d322e2ba8c8a991f0c2464752a18b42496a921c2f50a8e152494492a10a6614d46b68713032e164c342924310c138762a385491c394bb63989195892a465296ac7310a8e15242518532a57f151c0fd82030a9214d445481d4a543152c2a4846d090211e46b68da924e70efc0098464a43f16848f5c4930779477e2c1846aa32b151c2a48532a2f315242a680a50c0a105a82bc66305bd399e39a85389cbb1c4c29c40d79c2236a206ac0d501ae1e0a707c54b0a92377a701c04509360522653c5470a9613425e4d2430d092e1645d8d9a96fb08340fd85a1268e496c0854645a4561912441c3e507c6003c2ba87f4901b20643cc8bc9194d1f7e44488828ccf3054406858f0cce2fcc5be8b8517a600dc70183bb1032204c3d887d90f0e1f7c361920d1c1e397460d8495181e069409d830317b139765f98307046a2f62707c54b0a920434089811118122fa4336846a970b30547078b850cce151c0fd82030a92021c0ed8e1d8e6214ca5c2ce0f1c22302460a8b7d101a163c2a3854b18362e1423a83bb10261e1c3ef8e198d861332708c54b0a9237b2707cc150cce2fcc406858f08da125c24e8489181e306c60487150cae2e141dd881511121a141828bd89c0711b42408477183630246fcc661241137b608e84649bbf0ecc8e046678cce2df65ec825917c5199e5c2880d0b1e2df445d88111032204c33388430fb21e1c60787df17161b0c5e98ddf18362f646f1c3090469377e2a4854d0e6647848ef869b0b0619843318c0f08da30245f48c9109ae103c6024d698a8e152c5ffc6c309a12f26409878710321e6440887850b56360402685d300e618741608219257d2e2e24b88a8970b00e45ec4b7d9176199c60788a908da125c1dd803717a522ee2a4854d116717e420748a98a8e152439b8532901b152c2a683f307da2e045ff880780b20f923efc54b0a9a4d6438ed23917fd199e20c841f180918863b6871e8ae71c3c0c9836e8acb415c95044e39cf23cf420d8f3887a7145436692250aa90d46031927284f34894366419d8eee4652057c03f008a004c008844b24ee1594057819d1bba2e3c5c582790bde0c046fd849307a60b6416f83511c06104c215842d1aae4a64378855f09a10f4e703844b2652105420e8e0284f300fc0228ddd0226195c236802500220d44701841509aa115c42687b104f10d4601f8d6884f345dc0d18666833b159432b927708da0094113859504f20f4c184887d033a0b342b9829311261f3c3eb87d50fb6210c3d7888908ae45dc34286830332068c3b486f90e3a22ec459880d100e0d442714573833a009413c856524ee11b41e98309015e) (q (ReplayFast.packedGroup 6 0x16fc3388b9280971bbc88d8c79009609a402b854b0a921644178803519a2096411a87cf0fe6492c32a865b1b3611ac0098082809716fc9e98400800716fc2d583950ada10046948003011e012c179834f18564f32001c5bf0b4a16ac00187490dde15b420087ab069e4b0467a849d279915b62d580030e920e542d28d2909b30bc417e808f0f560d3a025c39505ca34a2001c5bf0b824f541f988bf000616ac02585a72799023e2a5854d1139012e45f85ab0b824f541f9802d16f216a42b1856b0ada15bc2a5853d0a9a30ac9ef87bf08da125424383bb2376366c40881131086115422b84d709b24f748bc804b02d2059c25688590f8a01243c1808f27e9012e2d587bf090e366c24a91bb0ad611b445f8c2b27be044c2e093d507e600b42b183bb1022210c22b84d908aa20643cc87b10dd62de42d485470a7a04d4282804b0b8626723dfd35f117d012e03c8075042a012c02487bf095922fe2d5854b0a9a16fc1a792c1279a22fc200849d247233d245fc5ab069e4b049e685c127aa0fcc01685630ad605ac45f846d092a121c1dd91bb1b36204440c811310861ec422b850d026922fe0b585ab25824f3413385c127aa0fcc0168b790ac615b42b785470a9215346fc920d1b361b0c23b81130776266c4cb89991022206440980d50f621e643c3813500ea17640bf850500961dcc45f45c1872a16ac2d288710b820d3c96093cd093233d417e8d2899eb0e542d585bf1b52100438e8d2905ca0bdc67a93e11a794b061ca82ff1a5117062df93670b4a21c41ca85ab0b4e4f3424c86eb0b461a743318cf505e234a22d3c395061234a21cac5ab0b7e0e542e093d525821d242d39367a7ae1002960c03f27a1169e2d592c1279a17049ea8b790b52169c2b1856b0a9614f42a480291a5217143e787d70faa210c3d7888910f24d9c6cd4879822611e422a813908ae1a0c34281570d8e1be443c52d5834a1c546c552c18b824f541ca849926bd171612f82348b8316ac2e285c108da120423b93cd1bf2366a2e0c3950b5617049e692858dd6329a925c30b062633d408882d08b83171401b85c11a512de62a5854d24722de22e0c5630ad617022e2c5ab072a158c2b585bf080234a49ce8c2b0072366c9e684750b83170492583bb0b864a122e0c5630ad617042e2934aa49b4d2411a47ab84d2015c6bd47958f2a1eaa5fdd2391a792ebe0e78534913b48e467a43958b560d3c2a3854b175e383c5fd8749072a00a46cd81131139366e2a5854d247235fa1cac5bf072a1002654cb9327992fee3a885470a961d7c2df937f175e383c2d593111afe0e549ef8ca917f6044c2b585470a96366c3e787d710861ebc22b813b0a1a132c24a91ba9b37383c2d593111afe32a45fd81130b56015c2b185470a9613442658691092a46ec6cd813b03461c7401d80831a52094c11a4d9b8ad61ea442184570a02142c5784d4189321d443af83c326e932a62d5846d08ee11e49ea83c327992fee01a8d28975f2ebc694489d899605ac2d585630ad611b45fd813927aa1ebc24c889d173a4f325d7c5a510e216ac1a7825d072a4f7c104875f064a151c2a58cf502222ebc3a493bd22d92ebe2d28763041a015c128915122f24f743a885470a961d7c2df84d109961bd424c84951b364f52438c54b0a9a0f8a3a4c54b0a9a48e45d743958a8e152c1ca8569893a132a1cac5bf0ea2151c2a5875f26fd0d3e2a5854d2472346a13dc25f19ed000e33387fb080236a406b85ab1a524f3438e804101ae1d642a582030a9a48e400185fb01320a1c5de836c800716ac67a82f30a924e7c9ee856b0ad21d6410183711952024c1ca8d3d069e0a4413d80030fb61f3c43843958b56151c2a481cd072a1cdc66891bb05162934527850513511c762a5854d0e39199e200811b1b521d8c1068313227a1d242bf866706aa4544128800f028605240e6849b10e9199e20083130e92046c6d4875903f6080c1b78d4127f2199c5fc81db2499446e134920a9c23160c2bc86129a8700e49604d41a5ea0264020811b062644f42c3802304760d02694c54b0a9a4fa23fdc4011b5215243fd8bd9273e129496a8c7f18e6323e20c8c88988f026414247fb8802311c3fd8c8f25aa30ac69482e505ee340c6a38cf98236073424e911a991f10046d493f9181d1fee62380d70b2210046d485490ff621d49cf8cfd1c22356c01c846f0776206440987d90f0e33e46478549273e167c3998cd508124cf46574cf9a7ba164412e82e505ee175467c8d410d864b6267ecc27093a30ac69182e505ee33f46a193e18236073488d4c2b8dd630aa70ec25904be2e5a708c4d70802151c2a4849d16a614445af4d1f8f322092623c40101ae311c68f86c30b22167c25293d5199609642ea88870fb208c414b828b1a6e30546524d1f988e1b0c2008da901ae1524333939f1c22096412e92d519ba15249cf86eb0832347a708c0390b2208d43e887870baa4f7496a8d9b883246ea623c4011857151c2a5849d0991309e2488e1090eb199c5fc47fb894a10066d480d717a630843fd8875080122a618982da90eb16443fd9335187600e443a88130f0e20643ec859f1b36309c2048c2a90eb15249cf8c47077610642368e1d189d1fee9f092a11875100662c94010a9236a45e9939f188e0ea406b8c210b22089c9ef93c51876) (ReplayFast.packedGroup 6 0xf40a44bed8b361b9c9134be98b5a16bc3b34bc78a4e2f1a5f1c099012a45425e3c45b031213e25d1c03f00fd2e6e17e83011c152e4e037832f261d2de63ae87570cde18922c0c5810af6179a560c06107c926762da83e6933301741074997a62e262e1308267263522fe0a481d6913b087c06e820e90f70b0452e487988f612047c64823822214da406c80d05e60bc47c1480d9e960c2484847fb8ff6426c1848f508ff70bcc1788f908f7f4a6416f47ab8a9a03841074759875e16f4066471d8e3a1d64563812d130d1d66099812f12e11c764a989b70262272a284c9871312262c4a9844d0a123e22377c605014a14a420a462d8c5a1622333c2bb01a24ba492f44eb814613ac20a463b81320a1a2d3c217035915a63b8930c89bb00d41848d8a85a3196416844d98ee2086c95e931c87ff0c2417a8c62826b0fb492840ab8a8e152c2df856909b202ac2cf8c730b224fdc6b081352776044c01a83ff17f221f469b873309ba14dc17e82f11a2a33c437586630d3114de01a916f046913762a38549032e068c6b384950a6d0ffe05584d918e64fdc6b08135006a044c2c882270096000c665822b17520fc402683ff0f261f3c43f807323220b042e943ff809601342a4939f1ab60e9c3c28d8107fe1e0a09ac0ab09b2137463940ab8096163c1f6863b0cce02ac09a85a704ba31b45ec8da9005e06849dd811305f2493a2d3c1350156199c31d85a700960fb42c793bb006e044c1dd88190f621f643a48c6d17b20be43ac45a78b7e1c7209ac5bf0e3a1bbc05586670c76012c1f6858f00064eec01b81130776206440987b10fb21e1c3a485d50b4e04d238ec5470a9615a62b48400826b04d419c813a8ddf02ac12e86670c76012c1f6858f17b236a401793bb02260eec40c87b10b4e04d419a813a8b4f151c2a481971cce2f640d18c888157169c37580ab04a60d2a2d3cc690156096466140ab8c76012c1f6858f0e3a00e40558bed27760eec40c87d92796330a055c71d007218ec02583ed0b1e16fc3758c2b08024eec1dd88190fb208d418182f10156169c9e586ef17464b645cd45a797d2169c5c040ab8e3a00e42c7804b07da16fc615840127760eec40c87d90006204c3c385d3046620443338113044e18ec1d3804d199a1e0c16080ab17c51c7631d871d17b11d660d0813a8e3b012c1f680030b1e36a401793bb0776204c3c38d690ba9199e31d804b07da163c9fb8c091b5200bc9dd83bb10321f643338c828ce34c3442788a28ccf4f2c66c463b80964fdc333863b277600dc338871d19b11d2617e82348e3b0fb42c783bb10261e1c00185470a9a098c2e98639088119c633393f7250a348a31dc58f0a8e152c2df8401273a30ac24e8c831a4633f431d466780960fb42df87fb0cce19c49768c888ce315249cf841918fd199e2a4939f0cce00dc02583ed0b1e4eec1dd88190f622044421811304b2097470e86710276065c5e38cd519ba330c64886eb0ddf169c65f467184ba096466186eb0b4e1bba333c03700960fb42c793bb0776204c3c388190fb21ec440888430152000c2a485d50ba61b0c31c876f273e167c338871d0cce198c34c87310e9208cc17e8303101a343c2d38ba28e93323c63f471d8b3e478439985830c1919c62a4939f022604ec11a819718fe2f1c644867109ae4e248f046ef84b20bc465f46c58ee249a2338cc89034a31b2333c66718c60c0c675466785e20bb463645a784d2169a31dc25d1c3232da2e1c8230fad170601493b68097012c047456f860e4b5226cc49927710d3e00e841684f71cdc1cb408f8a9615349f3404ba77217046cd84d9279a195c02587490056097c2c885470a9616fc236808f07e616a424d8401061208d43ea88892745023e26c93cd00961d2401585910b7e15bc2e2827b06120bfc0478667069d15be23685c11b3613649e686570b860eac02587490056097c2c88b79000614f42df87cf0fae1f543e888430f5e205c4448787116a174c2ea85a90c761b1424d8401061221e226cc04b0e92097c2df84d91b5210049dd856f0e39170e2a5854d247233422b7c49d18560d3c138856f13fd13669dd804b0e92097c26c916d250a0d3a2e0c5c127ee4f322e0c54b0a920ecc8e0808f0b82170c236848108ca482460085a88b87012c3a4825f19ee1f5444482f30cb216442a3854b274517062df939d080116a62a5854d10f515be02082f705ca15bc04781cd0236052a1e2c5a307891366089811109b2366c336808e8b4f0c4c1a1456f8a9615345fd456d84be164417e916d00122b02025d311009615f42ba85490a9a15b4082871d081e4d1c6bc841b1aa915b62a3854d088513662a58549021a044c2358d9a87fb1734341404b8dde31e4025808f0f560d3c37785bf07fa136417f82f71b5210049e68d3d19f21c721fec04b011e1eac1a786ef0ea21d7c2df83fd1aaa350465443fd8dde08ac1cac71d083622ec6bc422b8a8e15349e3420988f21a0a025c6ef00ae000c3b1820d04121d7c11582cd00960d3c192824f04a2094c63c91510b220b948bc8d7907520e549e6856d006a08d43e793f71b36196c1fe87cc8adb31e42c88cd104a60b3411580030b7e36a4200871d184e366c32d856d039a45922b6c09922f235e41d48759040634f41b6829704621f3c3e685f1050d0e561a787510ebe))) (q (ReplayFast.packedGroup 6 0x171c535833f04a2003c00c82dd02862594521944307e23c8a186c30d0d8b507c52e430d9aea0a6414b859904e215dc2ba8637087651341868b4304361b14974821f13a6145c2a98869236a2b3c0d8c12d03611b166ba944d0aee15d431b843b0b3209c41868b4305320a5c2cf87650eae1d3c3088431020e514c3b287570e9e1d7419f8319169213442698b090f5612fc39c845b03761b12186c3270c2e0ad4556821b24d250f419f830c9aeb094c2bb85750c6e10ec2d0858b28024ba467b84310422087c11987d10f0e25943088a690b3209c419386171aea0dcc533877324d215642e389ab14d6145c19f940b025a290a6bac59904e20c9c129859f0af2162c2ba87570e9e185c3ae8739289e1b0c19f8d9b248a22a45338a430ee649a4a218d75101950062bb859904e215d431b843b0b3e29a43b287570e9e184421881072802171c535833f28a70944a28c00f002e017c06587ab27c206f439c540181c21d943ab874f28a21ce4a00831327461fec52154518eca1d74a27833f04a2003c00b805f019606f43d5544f89a22c240b1816104a151364c7944b856a25ba8ccd19900e151262d58bcea71301349c48388a88f454c0b253a380824e8aa22c361041d510e6a0928b02aa055c55b8af90262130c57b430d84361dcc15a8aa5154205542ac886b0f6e1ffc0b882f10619510659e85c7163550fe10d861724d150f615a941f0b8e2ac2934c77324d21562a1dc515151d459e8b38174a87305543b9928aa60f4c1c26954378326062c23454358926452c2428f8d02264442a19c02b19f20fc4026919aa5bf34f496f93149b8f371c75583f11d6550c63ec8232a7f7125c9fd414d8ede0532a17c039046950b600c807ea85700ac01c8e148f4b08742ac87a501e5509e11c834486af048c1ab5407869642ba1faca5d07ea0fdc4f683b7098229822f7d407021507862f78df305e238ca0d9c0df0af615d43b28763043e02fc06081bb041e509c8ad41b1836207840d95429806a08caa13c7650ec6056c10781830486008a0f1c6d3115a1eec0bbc17703c605ca0d6c1e9035950962638086a8471d5c3b1874f0eba457446151b78a32330c8db81b2a55f27a41608914923324649578a688aaf1db42ab524fa82a018c31a899c9613134c2688483097d24b64bc82c1125a267a55ec2c11275267e160894092ff062c350492d92020ccc19c892c92f325fc5688abd066625e24bfc99f06720cb44bf499f96120cac4cf480b90160b0415a892aa41f493c15a920f12de0ce455046c593a61b145a04ff3942a0cec4c74fbd942e0afc5a44f1785ea3c5a791cff31e460bd47de542196420b0449c52338136031a48cc91924660b04489541f96420ad4553541d96922bf45a186ab27a14af695e82b5057e27caa0dcb21057e282aa0cc3f11d2d505e0c98370a57b4af450a541580c60932705c5ef1c152c1e0ab8155160d09e633a82790ab1504e33a930c9cbf397c73983ed1cb122e60c988b8943f018425b83e886af0d5c16f4949943e0af44a45411826247647bf83f11f19503e108821f131e274c09685172816154a405c80b127d4b4e0aa92d2a57b0ac45574919a57a48cc48c540d9ef621e47c8540b90d621a43db91b502e207a40aa81ad1385502631a8440a80f088c22054058ee2500e10d8558a8030944007805f27c21eaa5eac04117a94fe60aa928aa7ef003c9f053f58c6a11129f4c57507de3fc49f3c43100c60f9a9f0c0970376032a8bcc01122f14f7e4f482c3123d4f760268ccc904f0f2491d84ad109e209a4f6ca5f14ba0f2453149eb93d627b44f453d786b60a1a4f6c3c913d94f564f3806f14b94f463b8932294b31d943b182dd05b60d5c08f820e94af055c0aa8a57098a29629e6c12d278f495c2ac53bd879212b29dbc9e7057228e29d1c7650ec607348ac525fa4be22aa974d2e9273b08140855389a3fa01ca9bfc635088d4dd65248a8f0cea2a325eac1cd17aa050a26cc4d914954d9e51c82bb12394d5e0e980c8a6874c242355341948619ec5305323a75a156298eca6b2637290c19c8964935f04c44d752e98aee15d43b2916f02161eac06f8636a5b3125426952d58dd6134a960c6ab0da14af615e8a14a55f247416189e6a54f48942ac529d86762592940c8a7111d49a6436925f912218fa928c1051bf9493e5a48acf0672263a925cb49241f0ad455852099486470652d837914d946ee04c80c69b3715e42bb85750eae366c18982dd0032062c12882ab06dd46460e78d32983b307409d5179802e01fa54fc67b0cf22a7a8b7c1f303fe042a8b6c11f05b94536082803b018d450610f81d49ea310b48d94f4b82ae4a2a733c05907cd386606f8df9843e042a6cdc75706d60db415580a10509362e15582829943196c6504d4184364a9a3d3c2c30f4d2e762c68b9c8adf11cc2b74cbd85e632f243ec03110f932de2c78cb69a7b0864957455786f2155a69cc877241d199e10e86668b8b16442e24749806a1d2209ac58f026906761cf819c9a6f00bc9a04d2981b24a7267ec18125012fb61368bec99f300ac8c84cf7807234e267ac37f2645334624493569987085c8a648b5874a22d2450c2291141224e1138892892312449a14ca98a924502648c397030e0dc226ec47909b9323e98b825504c63822613c4e5082930268a9814a97f7) (q (ReplayFast.packedGroup 6 0x167c3a7875d054e1ef4405893f0c6a2cac4138b490dea0cfc262832715fa2c1c2848b3a904f202c41389cf0472202a3dec2a702e62c840d485990b3e15dc2ba874f0eba10ec31b8b2b0f7a05cc0d480650c2e2d2441381b310522cea0d9c3c903660fdc42a81e5108210a2414c17310061684260823915ea2cd2413c333104d0a9e40182a726fe202a153c173168616642cf874f0eba0a9c37a833f0b32167c3ae874f0dea0c9c10d81a900ca05cc57e815502ea1ecc3fe8829263e2cea42bc1090f5520a610d81750f6e21ac2618b350a22154a153c173168606a40328b49054e4c2c413c23915f90a9e0b98b430352200c4138b49155e185c13482a68fcf087c3d542a78ee2086c03293010ab207b443387e7054e0a2c14781051d21209e907880382e629a2284cd3d07921ab49ec43f782ae06cc8c9817482e705cc48c86c50c6a06a41fb82bf141a16842cc859f0aea282c733895b057e01943a7875d0a123ef437a88031426131c2628a0f14220edc1e48fe10532041477a4803864e1dcc9458d4102ae284426189f90262283a284c2bf00ca185c3b785c70c7e295c186888f142620a491d8a11076e130450743f793ce16842cc85750c2e297473385cb07ee25941868a67098e131453089ed0a110fde52f8a5d13ce019430b8a6b12ca172c3b7863f111e229c42988290f6e0cec0d986d302ee0fdc531848114c21304533830d843649a20b9c17327ea202c9b34173861a06a42bb8575087618dc30885990b3e05cc3a7875d0f7b09a437a417382e601942d085990c2e1ef44c2899113061dbc2e38a570c7e0edc44789871052130491d89888f7b05cc3de8b230ede16842cf823916462bcc3558155100601944138b19098214ac58d883910024c7a41cc8570f7612ac0bb844b0252129a413caf31646200c03283450d5620e498a88010ffa1eec451817709021b32401c33304722bca3dec80302e601942d08599047244e441385c715fe1ef4a208af5117d1ef60aa83c90d5a12b442a885910821ef493281e502e92bd61db834510733f1c155828b2039209e0328a5710721cec3b78aff02aa0edc4138b3709822cf252bcfe9020a0a6477d48398c2e18fc4478829114e0fdc91d88392582295a565c3b70a3a3be252bcb3d076e22fe2608b3690732be41db84c115ed200e30b8b2d0ede171c31f888f114e20e436886ab100520e6199880384722bd20b9c54f00ca16642cf874f0eba29744b28a5f100629ac37a833f098e131452b8327148629545308a6302620f2435693d902e5200e4b28a5d029a08e452a430d861a200c15a94091559200e0d4830d00ca16642cf874f0eba200c37a833f064e502441c48a5803a061445f48398ee60ad4a2593f91549200ea0493e928950c360d480650b32167c3a786170eba299c52e89650ee6086c93485c714d61bd419f832727f229520d9c157114906a60d981a912320c3431a85a10b3215dc2ba8a6916562854401822325d2506c7a888391f7a131c2628b3507c62cec4c783b7079201bc72748399072263a44acfe904ae395a41cc5cd00de395c732855b083239ba284c3b721d10fd627d84f5031a47fa0d9c5990b3e1d743a781a90aea0fd437a8919061a16842bc85770eae200c11184c7098a156c97494230c221ce47a893e10366004c02091ff09ea1c74284883928360afc4d3940f141d20e652e89ab281e29821fac1a912320c3431a86171006088c974861107ea506c15f8fbd0ede171c31f888f112a229c41c895b0152167c3ab874f0ab61ce40d989a714b21b443548a110982283c1db851d0845296619c89f887eb185c4f38a5d14d6172c3b7863f111e20a44b289e714ba172c9ea83f49007502418642ad8ee2200a0d4c30d035208ec31a899d287a18d422285a116422b3c4c786351656167c3a782ad0eae502411184c7098a156c9748611166a2cec39c8131076e0f249d18f72939f24fc57e92df131d22961e486a9095906a618686350352111241bc89b1149200e10d88028dfb1dcc2ac463d8ee61542187c7fb1e5506a61868599047618d44ce859f0e9e50f413882ad04720aac19385a10af615e42bb87650eae1d8c30b86110bde02a48d994090446131c262855b0e724e8c52c943f03524aac06080bf0376008c27d9309106e20344e792010ff6078431e83f116362c7458586fd061d273e58c8b2707922cba406c80d1e4520de5628ac715922afc56583b7106d06a61b9871d071a0dc40c9817908c614240aa81a9138e272c4e794430a0e50420d4c213035205c2a21cac5158e503c4db543f92f62bcc57a8ab715ee2be409883b707923dcaa1ec59904e2509c186540f876e14740978f78a817156c39c53b78472366e1a28270829b171c0a6430d8d8a0c346bac80b26ce29a2362d2bd276e29a2186c6c5061a15d42cf85770c6e16641388327087616846ba944d08621844a058b43287a0944567940f1b364ba2a07c21f281e0e044e9543d8eba0cfc18c84d109a62c2425f845b16821404703900307e63f9aa05c3270c2e0ad49f48aad067e1dcc10d9269288650061f983f11fc14fa615a943d287e2ab26baca69061a16842bb85750c6e10c4308859f0b3209c421d8d7525d2366c128833f14d6171c70493e91fd1366e3b287570e9e51426baca670ee60c9c2cf85790aea185c108821f24d2) (ReplayFast.packedGroup 6 0x11ec79c479188fe11f482f463d8ee61e4431e548d81be042aa45c5b7049552262c883f1009a466aa43c5b5086218daa42cdcb07e63b62a41d04520760fcc710525fa4be326aa40cdcf1ba337441f68dd8a20b0fcc1f7910496eb17342e58b74a8ff3e6c14a8e94a8fb3f4c20d8fd6a47b48f49524e6d88f611bc736547b883e41daa3cc5a1193551de2c99006a8eb124c39c4f5d9eae3d8c23a8f5ca8e70cc452a5213822611dc90954718b6e0932a37c02d231545ce8b985950b2e417a85ed46f090211dc85e546fa16211e4855546d8cb21a12716ce2d04ba37daa35cfad27ba3eaaa34d46924313cf679e8f4108323ce2a34c47909024162695c0131a55519e32b8684a8cb48bc98b5287842e4a1a2d6c5ad28c716642f55461919e23cc15c88daa8bf405482882911f6541968328e2d1c4e0fb47125065a0ca0fc41f99054a8bb0aac912519b8056466c11a545b806e12048c553f98cda4fe2587c79b045d274658789d0a8b3085ca2952cd938e29741bd8b0a92d725ac4b24b0f961e0dec533471b89a61c6c268473d8ee6086c39e528fa59a4a3a232d30908c9191637e85c70c89515e7c484751ef1515676386c91d91502e3ab874f2815231e4638f3e911b20d4446522b8c7a48ac3204f0387de3c0aa29c7730e793c8e9148f232405117e1d9845f0d414a9e210883510d109e63b882788ad31dc49538568a8a317f4216840ea89f393c563530d918a355a8b3c15722ce4c32a25c49709a52c4e3b48b12a88714ac39c437986ee0de44eb52758a4649d2a20c31904e150fe28d83b7287b156c87c54238426241aa0ec5f50c15228e10e88a2a0fb3d5483e82f11f895046138892b807624aa80ec7712039503e5f28e0aa79b2c8c9e68982a7f3049c23453f59c820fbc85853f1925e250419c8900a7d30ce43d253e780ba12fa9efc03b00fd4f6610e93d0a4d3192493447a58ee201ac94681ed0f494f5659082bb154d4f3619c8ac4a737003c9cd53ad8cb24fc29d1c1db092e0752558c7570eba2ac29cec3ed07114d9e1f6880c968f1da45a3532387da3d5a98fc419083e3c22985c4a709a54ba62cf860a92ff063c4bf52df82c6134296bc1630689274e5678b1106ee274a966c2170436254a281cae115ba140c56d52c18b6a0f8a957c1f52739497e2ba925e9603055c0aa8b00a51f263410989d0a4d3166467e525f8aee18da92bc1331ef147c68be87388ec71d943ab87630e9e47c292ad0f9222e0fb488151018b8e39bc88083ef21ed464e07084409293025c04a820e836706cc4a451858eca1d8c8c98aff230948ee007801101d9017602e83e6929f025c4a752258bfe0a12167c2cf25ad483e050820ea3e3481c12851d3836a032a8dbc38715a525be48082b312dd464e2ff82828d1b1a3426950e98ee62d9280ec8a30d524eb27f9c5b527cd3fc639886129f83192c68f4fbd94be0fec5324fa3864a057c1264f23831e0a120b8c76d025a05c2752c76f0cea497c3654e4f8ab6503a0bec17d06ee474a0b8c51902e1382e02081429a7b48943674d1f82e6326a0d6c51702e3084c2aa886b10d21edc8da81ad02e133f62d685e6947b27bc15c8a3c993717d4307462d8c6218b21fbc21907ed323e92a816e988f18ac317860c97270e144d54b6582aa086c19593cc92d7326c535494f837a032a0d4c1a903c10b5e16b836c904f3fc41f78fe88da7209c4b1896b0266253a367c6d30e761b3a5adc1730c1d2cf66478261262d2cb655382b312712cae49e82b315592c760c484688aa31db428a8550914f19e433a8a2c8d9b1dc433a855110d621a4453889b0d9a1d048f84aff813a0a12158ca6d15660ac450c4af596ca2d6c33c8ae0907b33f441e8d28956313f40fe84be90ab05545c947bd8436055442a415981b205643de4aaf8cf62b4252bcaad0562284a4c2c675130906c605d81b08f7b0f2435687bc93e7285c1588ab093db282c1588aa6939f13444c484d2935f311c142809d021526b63b6928a8e2f226c38b471b890a12fa1e9c7690a2a086c38d874107a5262622d8d56930b1da428a821b0c41108e1db84229257015c03f41738c9605ca478c52924e90fde03583f691df0d5414148bf8c52110a38fc771070619d428a871e91471dc42ac488f816e26b242ad2570aa5169e0968219070a46dc07881e8856f0adc2d3891d056224aa2d3c913056f169c15e82b71471169e4f382b313e507a609683851986146443588690f6e46d40b781e90b4d1886966862090830c3c40683f103c120a60ac84aa904f209c4d789a8904f04b40978a488f871f0c2aa47fb9f460a3c75041a984ca095c0d4430f8ff606a618781a9200d200e3b98f4a8d4f01349ae8d1f00e507860f08e0a8d4b1a94748828b1d491a9614c828f1f2d0a9e1478e9483674f7c15f92ae83530bd41848fc082e7200c2ba81a9054e1b1431a8e67123205cc2d085990b1629a450a8b21165606cc35284c7098a2cd459d83c9076e295c12c8fe08d4b0a9ca0486c483672c8450a80650c2e3ef42e68ff30d4a295c0d983b71676130459a46a5964223c447780651686086c3b8932307ee4c042ac8d41283a295c35286a7167607b40a8815310ce00dc6ab883b09a6109c22d8b41080610148d0480382e6263a3ded28f08510a9e0b982a7131d142639d93bc854f05cc59088030b32))))) (q (q (q (ReplayFast.packedGroup 6 0x2f062fc8414977b177c2f185889707511c1074b7b8eaa12fa58bcf49211e0bc47be4b138b1e51da3cdc031046e1e6c05e48098b0a15ec30547f98afa15dc2f347c787461dfc31587668c471ad4192453da56607521fec01d0022050a1e8c42b05a745e4952420d8b32529a0f8d15317f5056631181588323528c73c81a51d75013e0278c8880a3152c2a68190809f013c02892a11acd01460f8865103e218e40288bc10ff2165c16980d72a3a000c6218cf883e301445e087f907fa165c01c82d30a8e153422380ef19ba095c8ce40518456013e027951d04a61944a31804f0b665472027c20d178215242a68b831ace013c9e18d96809f08345e08b831ace013c2ca934f1b75013e607820d17822e0c6b393111b0a36a49dd934f1b76546c169803104661f5444487d70f5e1f3c42187db011a0e9c1138b7b0a8e14f42a6951906121e3443e935b02761a149a68051009e351c10981990f1e1f1c0f88867101220045899315197a340c67a8e0f23ce369465a845506aa0f4458b4b83981e106c45d8d96841b0194106854703f61534085844287fb152c2a6804d1b810b4e1fe82d30b3e337414b8c151a8d1fe62a5854d07e60fbc06b81911b090b4e16983fd996a0a2c66e42d385a6490c60742d39b762ef418495192a3e546c04c83fd0ff2340c5c187f305a60d349f64b83861200d42ca87cf046a337412c925901ad1fe604c8b8287fb0264a8f8d6707fa2e0c68143fd977a36eca8c951b09020c2401a859527da0d3416987f90fee1fcc40b87d511320eec11a86850d060ff412987130d86322c91680d6977b547c6278cdd05322ef2926c595249a519a5decc0f013201045de551f9a8e0a5c66e551982260444a8c551d81ae096466e551b8cb2195ca8ccd031c1e3692310c76d0c41425608984790cae115a7a6d0951ea611d47a65095890211dc84a5517a82a03aca0055158312088429181d8aa274bc40c391f703b20104963485d90ba2142a88c6930d161622a87c3a30c661d9a0c8c5b107c506360c8818ca9d700eca7544fb8b3e1a5a205c7070b12102c27d550d83261c3c1b654fd8762167ca7e418d831a008aa85c03d24a5542610284bea4ff064c93f550788b6149499f47078e0e1c2c2c455058b2a11c438a830528cd47962c991e4aa0717e4a80c0a308292db62a285410a7e2db42608b66a9e753cc63854ff8bee17e427a54fd8bf21622a7dc48524ed53e62a28541012617cc1ed54f78afa183aa7ac4af1b2553ce9e58cc89a2f097468b54f186121712247c48f2421479623a83bb23ca53be2a085430cae11421fec30907fa2192a76c1cf248953ae04d8022a72715142a19392a9d34794a73c5410a86044c22954e5809a0f5aa71c02700e51bf637e92c309595386344868f0c59537e1d086b50ecd536e3518310a74f086403493a6a48f029492354d7887a500603194daa23b17842ed8588a0571acc37a47fb8ff60a641458eb4998f004c6635029a23a09427a4d4d706120bcc7a44ed3a542452c0eb4e15a05240ac1f88e14935326a448d80bb120926a605b80b913512e8e7888f0107e20fb46eb8ba31df1223e05c888e9c033a741798ed2904f3804a008826922324440358956a9bb25cc0348930a9b716f41f34e019c1237fc1f68e00a9b301bc03688fe94f329ec522867514f14b861ae92e0a9af3c8417a8fbaa9ab4a6416d4af595ea2abc56b867516b14d362ca934ca98f005c1274aaf8ce62aba5b7d157298e104a5b0cb6107922dbaa69c6690cca1d9aa68c6b70ece19a425f4fe588e23f92a67c4751ff953361848536a99711ec2408f28a9934a948ab94c781c64542245c48b24ed197e32f865d0ecd53161348084a98709ac91354c18e0a0dc291bc13f028248daa5fc5990bcd1ac635886af0b114b8e3bd923f0d5e1a2437a4f9584324b8a78bc40d086d3a3e73a82f51d1d01e678b8f9480ef087c8a0873703ad000603c800100ed2b8633c867315c152c6a588a1aa5830f8c96094bd8b721d9a515cbe90bcd229e4538a2aa7eb4f5449c50b7a7ea42da88ac46f08f6445251bc057004528ae5688a2b0cf628da501c5c71405443e887911709ae445241bc8370e31391e86390d907e6391aa5dc5b30bcd21eea10891f10f629da586ca61161a2b1a55eca61157a2cd24cfca6b133e2d22a5ccac507062c92a5bc79120b641e42408f40a96b11f482c54b3a0b60fcc71554b19456171c51454afa0b641c423b8f40a95b180420754ab8bee1832322c76f0c8952a62f085db019904f605580d6826f04f40028136a94f16c42f545e98b3215f42fb86dd0bd152969d5822e91030fc444054a38346069c79b526da4da3b1a503c9a714320dfc50354a18556523aa4fd07720c60fb482d549d87da412a80acec705264052836d05d1d8e106c83644dd8b2a1372a3cc64b28f12d1e3b88b46a8470864a114d8b8bfe362a2e2c02b0b8923c638188f0a82b16f4a0a4f518bfa3d42978c38b25e1136e2a084daa9373b8c76d83ed1db15266822903b07da40f2927c5b7249d525e218899c8b5b19242d64c8f8436323aa4ac0130032020aa49c059133952462cc860e954f282c59082b9154d523e02b9470a8ff00e40198e749fb33f6423a8fdea8d351fc148829d1d514926a3e8e92a433164c01b848124921a1a463d469118e48623c8c7911e8a) (ReplayFast.packedGroup 6 0x85c28b855310d246d42c388f707620ecc93f8eb70a4a05f4470401f81ee23b400d858711ee0a9446d83b111e223ac00f88e5087a23cc30f85010842236200fc58711ee0a9400f85850356238414292aa83570a9446d83b10b0e23dc47888eb01ee23b40bfc501107903de00d857b0b0a10fc307401b91c6006c47381ab01ee0a942829125075a0edc82d401b83561f0c47680f702fe1414479801b075a0ebc26393df11ea160488088e28357161c47b87c311da03dc75b88eb02fe0a9446d850511e6187c46480d1073a006c1d8850711ce131c26088f50b02238c46593df11d255443b785c700d608640ab84db1cc903de0bf80a90a0a23cc46482a511b613fc07b866711d905fe464858711ee1f0c476817f101214bc41a417f8b0e23dc3e188ed119e23ac1528505224a0ec41d9817f1d82135c761417f8f8623b407b82a50a0a449476240f78b0e23dc46788eb054a141489288db1192034427f852f0a562334473821502fe03dc3d091b5035604cc46e4835816e23323e1c8c9043a0a9446d850511e6187c89294528a0b161c47b82a511b6232406887c309fe351c476821d11c6154c4368615106a239c29888cd016e141241ac8ed09fe08742a98869106a236405c84229a8f1f0c2c388f70872554c47247c38f86202615283ad0762551c2b247c3803e005406345058a0a03ca2c3c7130af61614309450580d6232a210c2b50c790a9646e8587084223341d983b10a0a49fc475817f11ee0a94476876d070a085c28787c3025a232a152c2a5087e161c21083b30762141493f88eb119a23dc1c2954d11ca498c47945058a0a1084152843f101114162c3842111c223dc466855711d91086152801f0b0a0ec41d9842111d649fc28288f3050e49aa282c42111d63adc1d883b30a4a239c27f927f11c2161c4668f4711da085c8e58869236a351c46e44218b0e23347a388ed042e553447285050aa621a441a88d907f602ec2104f478b0e2334aa688e5075a0ebc1d888cf11d60fec286855b21da43f4aaa88e2919f148475b417d91ce05f446e45878af61614309857b0b0a183c15280df076223c4475858711b25534472821f0746007c2c2926b04720a1c46792f107f62374a22822d18fd161e2bd85850c260a94aa2801f0b0a49ac143858700420b749784f099e8e422277bc31b049d38067008f129d6f0ec41d9933e8a47402475b82931f490a96aa788ed11925534472852311c6520446682a511d60fecaa18ef70172236277bc3ad075e0ec477f8ef70ca20fb4784548191c6232400d801f075a00541d78197016e031432888cb00fe01aca405555876e0f2447384c111d1554e464801f075a00541d8852f0a4214ac46680c511d6239c47180b707f60edc77b5551875e0ecc35586a911be355c474554f8a9e55342214523aa9a1112152c5230549553631a83af076203ac21b554b83fa07d40ec4e3da17e0fcc71e55498dce4dba152c1890549551e46488d90566236aaa2c57b0b0a183aaa1c01f002a10fc063554181d620aa869d0c90836434aa9dd2892792075a8a2d51722a1215e19d8992841b0834a6b8084841b08340428351227e505442b91bd19ba215ca009311282a545c1a8924f227e48842dc930302c60e8c37887670c060a1c08491449e37243c1829088921f243c79682ef1e35243e17683071f85215ea008351227e058ca0a83a310ae0d4489f9183280201641d79311282a545c92792210b7210ec041803f007a52542de83a303e60d84aa0905705be1efc2c185790c16243c269953b094d5506a2288c4aa7f1d9c2769532aa731cb4a9c553d8b3e548aa9dc72d0f0154e63928766921f1dd4487902aa28b083ca228367228a188aa9bc21b131d54d621592a4aa67534c234523b886648eaa98c4af094d16e62dc86bf271d54be3938c8aaa5b1dd437a8691099554ae2dc86b3271d54a627684a6a92718a4a494b179e922c5aa93c32b140954962fa85f70ecd305e2ba8c16a507165c94146218cf61882a91d1ed0b1217ec8a846218a261882a22c31f288919be3a5866eaa4317d42fd926eaa3f2bf44c7832b159d1a3e344868f0b114a0e01c9283077554761618a0eaa371afc1a3551995520ae459a54a781c2036c20954a397c6032a0cdc19b021e04eaa3bc2551a87165c6a154478e624ba248fc5fb0c75243ea70868f238d23f648f9447121e01bc47e544780da01ac4aa491f93d2247c0348966a86740dc1788f44962f2c5c7f543718e1a0dc28ced30909ca120c232919d0966160ca19488f911e247a94bc41526da4a5aa19c4eb041d4f0e30084e908294eee2159400a6ef1784358536da48e4884208530d813e10bc208529f89d252b2921cd5108561fd4007801117b60f9a907c42b07cd479e2128d80a33b13942344f4785e60c141848f46a11346741788303211146767b882eb1ea542f686f848121913d7698691829b8315dc2c1869e9b77097ca194da58a5611226cbc1a106f326dc1bc89c48cd71664335413d827a197a6c2c54b253d0b8694c82e09acf11b404394b69a8f14740be4d038af2182a67ac59f0c1d33768c18239069532d632b811326ed212e2ca936c83cb00449b040fb822621f41818567109503d607a81e501f5322615980d101ed313e17a8fb498870fcc6664281850202749074c15a17a3d72607cc8b0bd9)) (q (ReplayFast.packedGroup 6 0x151c2a492e323be4bb464a82fb18da07449fe52eda5c6477c17f82f71a9e4bae0558b8b009d4b8e05592ed009d477e8ef8c95060230828efc2fd05fe31626d7c0ab2752013a673c2f519cd35e6015825b249933ae6758037005a2e22675cc3b00522ea257dc32b15f5336650583351305335601e8142985f30bc6a782eb1a1532fe2d985ea882f477c20b4caf882e356a617c2f3060a33aa43ac5490a960ffc6ef8875189530162a3854b0de613425fac59505e651b25bec6570cb2320c7078c629103220465f4b7785662aa25b0c6f3069522066ef8cd890eb36bc1848c8287ff0ffc62c8c2105e630ba1ffc3ff1a160bc464a48718b0615e430740ab8156142e2a3854d088107ee2d0860e815707ec2a685490156103c2a3850b16fa356a285c1fb0a9a1524055840f19aa194406b80030c72151c20f858f180a110c0778105176a0fcc01682650ba622143cb80730097013402541fb8ca2106420e80d70a8e15349e28bf9088631cc66581051752099407780030c72164401594d71aaa013444040ab8bf215f42c19101015621c46bc81fb0a9615242a685150a022d845bb4203801e2fd20fdc6510afa160c88085f9015617ec6578cd503f6035c2bb85470a92496c6ad83ed16be142c5b141fb89fe151c0fd82030a9230146d4828f0252068c0eb89e1136102ae32885470a9a10740558b7d10e902ae2bb925b015532962c68591192902ae20c865101ae17ec2be85f10c723294665822908320ea400185470a9615341f184431aaa04145d483f104ca02ac6b9858d071221fc3e68cf18cae19646b08e0f19e14b7623486610dfe1ce2967c39f0a8e1de438285b4a3130efc1de800f231103ce10c80f2a58713a4a9452b98eda4a32414c6ad105132d6180816b19694ad6089847708a94ace28a850b15d902d605a92eaa52737dc96e8e1ea4fb3d1479982f31e3126660308998a4c744940eb4605814a181414252579fbe0bd47dc525581d2008a8e9d2ff021508c62ca82ff04ba2e749a482308f931f241ec4b298226115a0accb29155a2bec0ac8b38911b025c8e9485d8eba1d3c37a45d9844e5292079c0d302ae01ac21480f28847108c44686428baf16cc13685ea8ac717642b185d68b6b16d4a5e444d90ba113200ac0152a4548fe00a953c8d1f00543475237802a4dda5dec015177948d600a9510a3db0054a75440b802a102a383c0150e0d063600a818c8a7b005429e4a37802a28da8e8c015246d472e00a92b4a38f005495951b9802a52a28dac01525c51ac600a86b0a35b0054a70511d802a44724bfc01512fd468600a92b88c5b00543164b79802a2de28cbc0152665461600a9324a2ff00548d6512f802a47b216ac01505a9449600a92cea203005491f4625802a1892877c01523a142d600a91c6918300544604eb5802a46e20efc01503bd033600a80cc82b700540ad415d802a0572350c0150d41008e00a80228b1300542c44e779cee0c2475a4e8f9d1e3a82334c66909ce11aa627cc4f1f4942260a383908d570d2445784da873b08041ce414b8076052a198c6ab06613c6e1b98f1a827b081c09e4d178b22345a4cbc065132d006e01c801a909700c44254b138b2e2c4a41cc49927191f1e2a387c68bff0264970421782ae20e20f4c21703d10e162ff918482e30e140b846a787e21a9a13ac25f291106060c08274a05b3a8c1488e8c912f02e444b5009a75617122acc76d0ab13d1ea60838c916f131c1a5485d90ba22da760ce93051e3e62753c28b05323a9a75bc7030e7138fe25a83e88a5b088429681d688530f2441d884f08521d149de4e398b6609b49054d47895e0d42694c6d70dc61d9a608cc11020a45fc02a80530185322632586530cbd23de2cb858f1f6523d601f808091e7448c829470d802a1c24386911c8323064491a48ed842e085449e40fb834203ea475c1630d7e2c22474cb352a3a24ea473c5990c1523964728e4307e2432a472c3ef07da392a471c593077523863b9858691bf0fc485348dd962e4d9c18748db9dc60fb476d48d99c720fb471f48cf87de0fcc85a444d8d5a1132466c65120c9232e961927c91931dec2f286f4914740ac265483d8eae1ce241ac3f3205920262ad92548f8742a477047a18eaa1ce238bd0f71df6107487746a59dce10647754667843a228c05c886d0c2a3222226c44d1051113e77c8f0b08ea3c4a1e7c3cf089e4682198c5cd06624f622c3c21b278d161629884a68b030fb479c41b1870206c226dc6a509b515ee9918f588a0b0cd419d8ad089b7402c7d382931d7103ce3cf80f288b31c5c43444218e0a1ce21d9c44108920ec60708436875f106c86a43ada1263b5420d908e873b080c3b342a58b2e50ba0d5c18706d105f601c84752499052e0e9919681ef150c2a084588043003441983da803f089c018808d2525006e2cb8232802b03dc476801f119a085c47182a511b600841d680150a2e154c433883b02fa23ac69488e511ba006c0d588e70a6a052c1db925680370ebc00d80e1076210dc30b843d11e603dc476801f119a085c47188f51f8219120d5c58711ee006c1d780f711da007c46682170a2e154c433883b054a236c0be88eb1a52239407083b1086e237421e88f30ee6185c3ae912f10da2244348863d0c7e51842df86f5067e232c5b288de82fb03dc476801f119a) (q (ReplayFast.packedGroup 6 0xc94c47b180064be23c6c00325f91d9e001917e8ebf000c98447518006449236ec0032535173e00191a48b53000c46140c38006030a2a6c0031161152e00192068a93000c69c454780061b72285c00321691286001916a891b000c8bd4401800646aa1cac00322c50b360019158841f000c8a9419980061d9a087c003041d035e193898b167a38b2055ce631ca2107c6e9408f8006534c9a14051800606d48ac404f800626641f3404b821e066409d40038a160b3400180d700a215342a5804b100e0fb41ca4003994e4b8c36182cd011e02ac02785470a96000c265846d092e120c2008c4b18b2014432b8bd30066462a200c2cd076a023c01b840128b6195c691888128ee2df2200c2cd076a023c698888128ee3252001c3270d860b34055804f0a8e152c26586f308da125c06b84010006163c01b83bb10261e1c2e7804b00ca023c2a3854b15b22b74401897288af015c1369278859b4f1416643cd83420a743cd42cd879a0b34047854d15aa15241fd8ada879b22ec6ad42cd8156013c2a3854b0996125c61d84831ac2044c23684d10d86012c9888d5510ea4b8c6b98cf1011e15242a682cd18e60f2c1e483cd044e165401a8ae30d0622643e687830be202242038cae859b152c0478ac8845715fc2bc85ea80a308ac025d2e30156013c2a3854b277e02ac02793f300962ea422b8bcd0b2a0b3404780ab009e151c2a58b890996134424684830d862eec32b8683113e1f641528255172d012e22b82cd064e023c055804f0ea2151c2a5875f0056096c971804b277211b4249848309a21b0c37a8051264616549a58cf10cae0fbc6bf404b8a8e4ed497182cd08ae096c04780ab009e11b424b84931a8630ec6b9816b059a115c12d808f08da350c055804f0b2a4cb4004804b009a4d6c06b85a900a212846204457971e0b34055804f194e115c0b593c10d86023c6398c3501ae01443738c79192a0fbc5be945a88af30840948da918c62f62166c4570f6231cc1668bd91b5204a43c647b1859a115c5ec8b8f1742023c65386c30de61bac06b8da9192a0fcc5be848128dd115e5d084570f62329c015808f0d861bcc06b800304be0fcc5e747b1859a2e84055804f0f621f2c6d4939908011f2e3798c2b1b5e30ea3d8c4570056089c166808f0156013c2a4854d025222cc3c68bf91ab60ea404687b1092a120c6b98d610b2a044c3e580d7009640223e5c54d0a9222cc6ad83a9011e01446aa804d1b6a007a3d8c2cd025230ba3c6c0ab27c6013a22bc2cd0156013c3c6812908ae4f8c5d44457859a115c5c0478d859a36a45c04457883622ec5da42cd811e02ac02785470a924e1422b8b8f1752165c01c8c63171212349dc849509062f345dd8113059a1f5c3ea87af11122fcc09d42cd88ae02ac027938517522e3c5d0808f054a3874166448d8156013c2408477179a12345dd445797422e1460280d70096000c055804f270a023c2a3854b18c633ac20087b1044e16442e28bc30f9e1f5c3ec884309960ea4055804f08da12542418d731ac233c408984570f96101c3c647b1811e02ac02785470a9231cc2c783f318da11b424a8483116a32546418819102a2df408987b111121a1472e813a98db023c055804f0a8e152c2a484cd0a661b0c375871324323252631c0ab27fe013a61ac08f0156013c639858f07e6484c641848d1c1e325461a8c6298d311b46a14b85970a02ac02793850a8e15345da8d5b18fe2f0c06b865108812f0e2cb808f0096097c1f9919b01de165c04785470a9a000c12f85c50fa21e1c5e1844698671f443c3838897e73974a3348818a9615246728bf30cb2195c4404ba1974202ac02785470a96132c24a8c32986b164c6734c339a62023c055804f0ea2151c2a5875f0906125c2688d231866124c36186f50cae3454028945b07de346a285c6510a1530be05592bf009d306e2bf869c97e7023c665918b19c92e2e37994c290eb0e941d38d54859b301406b408f859a02ac02793fb17e62e2c055804f10ea023c60d8c95184211e465386c30de6035c6528c2f243e31ca617c0030156013c2a6813507da204c3c391bf0b9d306e5c58c1b061230142004c1b8156013c2a3854b277e306a615c0ab009e124c2a3854b0de6132260dcb8b180a2fcc06b8c1b04b2339260dcbf31836035c0478c591856486c09a88130f0e0fb40018d6923dd023e2a5854d011e48e45f98c410612364260dcbf31ae60c2461d4bf3859a30bc5c542cd859a02ac0278495059a4d7c5c542cd97e632546a78303059a342c62c811b0156013c24b93691b52306a5f9cc6918da0c2461a80ab009e36a4a768bf298d302ac0278305060e30846d493ff17b130ae055804f089612349f588749717477c9718d311716343c1828c68975f00741434b8ba3be4b8c69880ab009e31a41848b8b18651ba624a869e859b0b3417682eb23be0bbc64a8c690156013c5d786e9092a48325d7c0ab009e151c2a484011b52128c5d78bd8859b477c61582f5059a343c9428d4e859b30ac16691df05ea34c4055804f0e6a46521ffc4950a650b366158129059a02ac1ff804e985f02ac64e804e98570b348ef80ab009e30ac9758c3307ff32741ff47b5801e1ed2615cc2b185e31b2615cc3523be30ac6875323979a35cc1f78d90a5df1b9c97752ed892e2fea8efc0ab009e) (ReplayFast.packedGroup 6 0x27cc7498dfd051e0fcc7cc8fd303ca4bca1ecc9f307b227cc749828f193e3e625f7cfd3051a3e6a555cfdd05363a7a1ecc28d0536327c745439b8b560134016858f071221fc44287850f2e205c1ec839b00e622d425482b307f611b455591ff24fd27ce4f9828b052e020c62d92f52542407c5f7826f1c263454328941e9a2b0fbc81086f318eb16c45db4bef97de27ca62dc2971a2a3a9a5f7c651257927ce145829713e64bd481392a1203e2fbc0828e1307e6164412c942b01de507c31c843d28024e248104bef93e60a2c14b92f52542409c80f8b2d07da0fcc8108e1300b2316a4f9c9f3052e0a6475392f300224d8477385fb0506028400e86051dd63bc412c8bef0c7210f432586530dba353c6e683f318ea16aca008ee89a9f0a5c753829925e6004404182691a9d31d601c85910ba6221444388170fb20eec152841908da3bbc0a48c751cfa35561848ef297df0a5c14c8ea725e600449b08ee7014202742fd8bef283e0fb41f98ee91b9a04240878cf1943e15d430749f3852e0a6475392f300224d847738ef1165a0fcc8bc8dcc91ff09342dd819d1915189e18993a4810727cc97a89f301064bcc008862708af3a4c302936128f909861f68d551fa9020e4f992f513e634543138299010627cc979801126c23b9c6e682711de20fcc4f6408393e64bd44f992f30bf6004400b80a10506098404184570c9223fa22bc9f304c20b5e2cc932a84c327cc31382990bf60a0c97980a1002e00443028eeb19e2098422b8ef10b22356ca0f8639087a0b5ca008ee90712221444388170fb2194c9b086dd1dce00e41dd8d17083211b47798c751ddd356e3138cf113e64bcc008809d1de202845f7810926c2043c77383ed1dd235562de8a1e9a9f08344f68ee907da4d847734cf193e633c415b8d1504e134e67ea8d1b896a0d4268ac5b325e617ec2cc801701420a0c2c491270e120db2678c9f3193f45e49794c6b86023f7a4f9c62713e6327c7cc828f1d264a847e98cf104e237f432885b30b3231aca0f8bcd07de34c47ea4cf199e2327c3138f99051e04147494cf193e633c468a827099e3327c3138f99051e24ac7494c9f8c4e0a2c7538cf12542407c68d8e130ca216cc2cc8c9f283e2f341f790211a633fcc1ca4d1b9a36189c0828ea69a3733c468ac6511ae933c63138ea713e609c402b810518b74f7c75349f38c4e4af44f98f990ca2189c1478e93056e3f744f692a11fa60fcc92849f3a57a1944313828b1d4e0adc81389ed2542407c1f981051c25189e14b828d0536189c74589f319e2346c62d85e51a29316e62d8d150b32177c30785f50bee0e5268dcd1b1a531944691c5992975346e67889f3051a0a5c313829b1d163456082827099e34af432889f305360a3414b86271d163e840828df513da4a841f98f9a989f152c12849f39016194415b828d052e189c14d94111d1523ee4a480c68c4f4bcc9bc85fb002e02841418c4f19e223ec31389f30bca09c40848613191622ec2cf86b51191189e3bd87050c121ac40cc848d0c4e46d24f9c6130aea093247dcc4f19e210f42fd828325e6028414b829b25ea4de422b8fc113e623fc74f94011d2e23ec32986130dba1c142a5910091f7168447d8e9507da2c8a4f9cfc105360a5c4f988fb0c261ddc0ce86dd1a1f16ec8804cf18bf60a0c979801719e2184438287750c1e15d40b988b104a133c697a85fb0536115c14b924b11f6183a627c5fb05064bcc0509379056e202c6788fc1189e1ddc38286090dba342e2a5858899e31794653d17904e10b5e3ab81730c4a0b5c3b14c4f856e202c2fd828325e6028497a829b08ae0a5c7e0937b11fe3a7c3648ea1120b167c30948ff8bba166432786dd0b1123ee2cc859f1d3e1b24750445791f60a5c146829b1f2e4bd4748426191f6095413082631bfa115c7ee48fb9f8a0a2c14c901b25ea3b5a099cca7189d04be678812f11fe04cc47d412f825e04c44824cf1920624cc096890a99d70bf41808fb499cf057425f4ce58146043a665c70709e932be08f8164994f0c24a194ca58b2a00d46f14c9d9f5a40441498ebe992b3e141848ff499231f2c16e44f189e20e72644c8c50c8e377a641c303060a3d1263fce911f9a068c78e418f831e062c0114c7991024bfa639cc9106d531b610f878c98c73c2492b8f1e98b3168400a4c4b86aa2312620c05f00b6043a61dc58d09024f9261ac1270cda358a617c3f304be350a615c6572569308601781a322ed30461b0810e90c3120443091db11c5302692791452829301601e82cc97f32fe46028f8b08f63dda602c46f08e23df25fcd4571f1d2fcea0a93a5067e460a5f4c0a1021d2f667da907b04be38ba5e9c1070ecd2f3e08791c705992f362cc90ef2955266689d89f88007000c4cc45b5800616d25e1c00324c52eee0018c10976b000c6444ba9800634a25d0c00329a92e5e0019524971f000ca9f4b89800654ca5c2c0032a712e0e00194449703000c5c14b7d80064b42571c00322c10a06001828085c3000c1704adb8006467256cc0032a1d07c600181f088cb000c2324ad5800653423dfc0030f7d28ae0018a2a9293000c4a4498b8006534a32fc0030cbd230e00192c09177000c81445e9800617a2458c00329bd22760018c089103000c44e487580062fa20cec0030339200e001906a8f97)))) (q (q (ReplayFast.packedGroup 6 0x390c01585910c72140c07794d72712430a281c099229a390c01580c92376065c02085031ec92ec62cf8d0b0c25140e2c88309194a1f5c3e887af0f0e45dc1c490c71a8e430a0bcc39b01060aa414b817d013245346c881b3074605e447288f529ae16f42818bb5247d23d686883f31c89140e4728597019246ec0cb804111ea0fcc8708f6f0a06434247ac8e50b2e379c7268e450a07120418485371a8e044c7234179852e0e6c0be8099229a36440d98653123e020c31585fb074605e43098d0b033a1c1439c85bb0b121f2c36e92f103260324065843f008214d47848c6882f32ec42cf81b30c120a5c1cd817d0132247c14c843f11ea05e41b081870326032c0208f090a062b7494389b891eb05f408380830b3e15e41cd82a9123e0e8c620810f17a623d45c1916c9763167c2bc839b01060a5c0be8099229a364466391bb0082282c11c82dd11eb3c2456247f184422ec2164c7ed0591115e3f882c8854b42941848f5482fb020c0d9862b073617ec14c8297074605f42cc864f0b66162432f87cb13163bcc8948eed0c261c4c877848d0e721ae471c8dcd0056095c926847508f23b9c9cb8e7c82fb06cc31c839b0bf60a6414b808307463bc412c817d29ae3ba422b86091a160a941f883ed1b9a4d1c77342a59de616441c48885110e205c3ec8ca51cfa0f04773803907760a9468b847522523b5c61a8eec88af164412c863916b6184c773859f00720fb46e983891dae221c3ec886508ae0c4c894417d852e0a647788259010606cc315839b0bf60e8c66887130eee18246858ef311ea08f488080cd0f96262c39c91291dda36bc0be8ee69b5f4d1c93091191b5e39f247ac1b30c121ddc041862b05320a5c1d188f51b9a36d41f88ee906a216f43ac8d85220136d612c8a0a9a1718243bb8bb50e42342a668c29705323bc42c882590736020c0d986390bf62d6c7738db50472377c6e683f30c2615e42cf84571de617146a187d1090211d43c38e7d1dda0e246688ee89bbf020c0d9829705320e6c2fd8b5b1dce36d411d823d0b2209641348ed71ba60fb477492db27220d4473e8eed09521d2430987cf0b3e210c6158ef29ba700e412c86390c26167c77986c91a2e4a542b14db584b20a6414b88f5141635fe1f98dcc96b7168430948f584b20a6414b8057041a23d47748ee707da282a0d9c39b0bf6020c0d985990cff27cc30641b38cfe4a841cd891f010606cc06f80ef0bf60a5c1d181050c22041c3078d910e2615d42cf8d7f047609c45e98b5b2196390c8668f6500560c2413a90c306a212bc8638daf88f249326d4ca1f18212d6e38982971b2200e45ad88e51b520fcc87090d11ede0c24240924d06a212bc86c4da991ca00e46f38e4d1c8a0c24240924d06a212bc7234b5b8e0a21c414b8b5b08761de48f84d7f9b5207f48ad831f240519fe1cd85fb292219fa4f9c3a3055616cc6bf467f852e0a6477880830366037c077839b0bf627cc11c823d0cfe3734438860f18b248fc22b8ee71de609d46178ee908ea0d442578eec8cff020c0d980df13e608f42c8825905320a5c03e826926c23b5c77380390c221c4c438923f1de60bfc3648d17196e1f5477488890cfe1a1c32b84811dda334473e49f3873617ec14c82971b5e3734a0d83f313e536be14b8299041a3ba4a0d83ed26c63b9a5adc25316b60d84087811f1ac52d6e90192f11e12064c6a1846d286e14d45ad90da9b53026404183a30f1a043c065836100823c244fc4d9184b2095c7254d7f8bce35ce358850a836706cc1cd891f0106246411c86110192331c9788d6990e20b720d9c39b05320a5c04183a3055606cc77885991ac32f342d9839483670e6c2fd8299052e06cc4f944578af2167c7798457225106ce04181b3047a0ed414c829710f60fb41f98ee91b9a0d441719391242e30de55e84c1089106ce14c829703660fb41f98ee9041a37325f7c7290cbd2d6e2408bf893e707ec7734457861244f473e439b85160a5c04192211d4e0e6c93592a1203e2eac8118419267240921cdc08303ca4b94041428d8086031a0f2d52116b649ba041c0830ca20792041c1e501064af4137941f13e6166461b828d07364bd49508df517de0fbc22b8f9c986f07942cc8083257a09bca0f89f31bfa0e6c97a92a117de0fbc7ea84578b6230da1cdc9f303ca16649958d1483cb115c4f9839b25ea4a845f781e501de35841468fa11bea163c13283f3005a507c31c843d28024e247ce4d6188ae27cc1cd92f525422fbc0f280ef1fba37f41ec858f04ca00b4a0f863919e310f4a0093891fa9115e1cd810503c90e6e0f289f31556345430292f30bf6004400e80a1050633c49b084570536371474c8e9504ca0fcca0f86390ca6192c21e86dd28020e6c74b4cf193e6115c14d80831a2a4bcc9bc809d01420424087801126c23a542fd8283002e33c4329864b087a1b746b08c8b07ce3a5c1f694b89ac317ec14192f3003a005c791819d22020c5c35d816499e327cc22b829b1a2a4bcc00893611d2a4de404e80a10212043c2fd941f07da33c474b4d5b870e2c9222bc9f31a2a4bcc00884569a9f12dc1f24d159d820a3414d8e8a83cb2cb44f981e525ea4a845f7892b07b20a347d083f31be90f667ee83f31bf907964f98aab07b20794146829b1d16371497983f30022316e9b08e9483cb) (q (ReplayFast.packedGroup 6 0xb421080c9032e18ac5f180c700823c7c32983a30bf6247c5d881871fbe1fc424088e310c2110c4088fb9084a1e141b18d811a720662210c63901de33c216ac007010600043158be30ca64a8406183a305aa031c064800f0082108441385bd2802488407585fb123e2ec40c388bd039230da45ed40124420d4431583a3117a0d8c48748bd8b7a3c6c45e84c3095e480456348bd99ba366c1274421800e020c061800105aa03243158be3018e01042108815a442488c0ff81f726720762210c0070192194c041862b123e061c36e94b91a1e067216ac62b17c6194c95083a301be49aca90810729ae0e6c48f8bb1104e0b5414d94b885ab18ac1d1867d0c1206742dd801505431f2c78d8ac48003001c95080a90186020c1d18d1f0c222f8c389842101de037ca90926f07360b5430782731e3e37f47e98fdd07b2162c2cf82a1006e09947ef87e50902238c4378c4310322054409804d0f3222243c38fd5000222f4a00940508762c7a210c6110892111406380c9044214bc91080eb0082552c3c6891e85ab001c0418d1f17c6184495080c30746037ca90926f020e0e6c307891f0aea167c14d8421104e0d44a00843b15561cb43ba8da905a930de50f810e85ab030c16a8f1b159a2b444db85170b8e400a555c705121f12d40cc48878eaa1d2c37a467d9ab6271a0dec1c9037a043a22bc19d234e14ca223d52103f50e6e083839a85ab243c567429b81be0e8c060818725e21e3416a8c4102ba32ba130d221088d02963018ba8800f030c04183a31a2a17ec00380ef014a18e4a6b865117622aac1308e971d42163414d8dc504ca0fc49c48025005a316a14dc0c3014a19445558083074634542fd800717620984750858d29ae3a5c2d5863901de0a8c9b18e9507da0a6c12985d308ae221a14dc0c3000e0294a6b82611d2e194455593631d2a0fb414d8e9104c6282a14dc0c3000e029468a85fb0536184c389808329ae098474b865115564d8c74a83ed07462ec47508e9327a639d418392190d860d2a14dc0c3000e0294a6b82611d2e194455593631d2a0fb474986092971098606180a50ca22aac04183a31a2a17ec0038bb129ae18e4077829b1faa3f7c2c6826126c24d8c0128dfd04ca140e1f8938884c3030c0528007053610f46688d14814b020c00380df018634542fd867f155607ec0528e931d2a09846e2810b07e6087c210c9c707022b12130c0c31a2a17ec0fd80a51d2a020c00380df0cfe2aac1d1810904c20fb474b820d06a212dc210810e84c3030c68a85fb014a3a4c307859f1d42506c1348e9105f62b12052c0c31a2a17ec0fd8083000e19fc55580ef053602946fe82651fa60f646d78fd5018634542fd829b272a373430740a581860a6c9b18fd3000e042404180df1a2a0e8c05283ed04c23f54087820d084302844bf93ec814b030c68a80830556001c084829b01be0e8c2108503086e184405291f5248e064ca0d87ab2406047c350450381860a6c68a936319a110869b18502800f030c68a85fb1a0a31a414d80c31a2a17ec74f80071b8a19f41f98e950b424d845ad8839077a183c00884930ca610849f6467d8106030c68a8c69053617ec33e8e950b424d845ad860f00224fb42fd85a10e0a194c1de83a31a1651d233ec0c318d20a6c74f858f010634540038dc504ca17ec1d182ab10f618e43298bb11d4230dc74b867d071130de31c939506a2500474c84a90872351c74d865708ea22d4408881310861e1c95a84510ac639d426b86c328963a7233ec8850cfa205c4c588b508ea3a6a33ec02d10fe22143c2881726ba22d461d84a908da11d473a92051d3505f61d18d90800f030c634829b1d3e34542fd80830746001c9b18e9507da3a5c02c835125b612bc73a8e9b08ee39d474f94c51d220be461b8bb10ca63a84815867c800f030c634829b1d3e4d8c74a858f1a2a17ec04183a31ba63a5c43d863902fa0e2443f88850f0a205c5d88ea11bbe10940038c3b05c639d26efc0c318d20a6c04183a31a2a17ec6e9887b17623a8431c8e9f26c63a542c78e9702fa0e24442881705c64ce473a94cb0269374e0618c6905363a7c68a85fb01060e8c106835104d23a44a10865317623a8481586c9164536462cf923f17de1832634c0c31a2a020c63486510cff16642fd867e98d331a40618fdd1ba63f541f883ed1b2237f26e9c0c318d2345404182ab055217ec1d185bd06a2374c1ec8fd30b422d6c62c80cd0c1e194c6c24dd3818636440618d15272a3f5c20d8e929b9b1684a3e4c69818634542fd8d050186345404182ab05523a4c2fd83a31fba31a46fe826501e2009c6e68fd30b422d6c30786390ca62ec47ef858d27123f542de875906a2361462c4dcd9bfa03c47ee8265076a36bc2818fd49b5f0ed4013804d00e61e4ca3e878523ce455a634c0c318d236469b18fd298d3030c68a808305560aa474985fb18d2364421b80a5248e02e405d841f12123f6c2938179184e3f644a24d91876a33468ab947c98d30ed4281d39528f90e6e0208bd3111a31020d9c165021d030e0d9865101850a5e505817d857a24e2061c17d2542030a0bcc59f1fe1030e04183a3073617ec0d9817d17620aa414b8099229a36440bc90cb0b22433428188e52186535c2de8a1f1a8e03240618e47032e3d9423c8c3582265332281c099229a) (ReplayFast.packedGroup 6 0x52c11c926b244218ac1d18271068a1dec36f8daf0dd610048d383590e122d6c68f933908862b1426384c51632118c35d8bd50ff619ec59246bb962e48045fc82f11e9914b62fb87090b11052e0be814b0eee18242fd862b0746000439381990d7a3e2c2969137047a08ec00a8d8527da004403f81091cc514b6000814b02fa1ccc39b87271c1e3e2c13e80070c124d1c30485fb0eee18ac1d181990d621af411e82a9220236147d08e1c800f003c003435b9b0a1aec2c4427fa7be01fc00993391785052e000838f06ba0d6c13e827f06aa0e5c0a58f8b02fa18e412983a3047a08e411d911b05524f7c03f8013007a00fc49d846d0a5a184c2c5859f10561b0c26188c92a56059408788850396237449780b9159a2b4c28a8ba29057167c7c5823b27be01fc01e852d007e0aa411e817d000213445e3924708863ddc415493b80fe004c9ef8001072e0e8c49d82210ab62f0a49dc62b0746200a3efce9707da3a7a0a5c0df02fa00041cb8f8b043e01f41c7827f04fa377c1a8843d22ae0e8c3158a370ebe1ec4086835d06aa065c21f863904a6184c77e858b0b3e200c268846d094e1b0c0a5888511ba2b241e582990a6e3a1c73f83ed1d010f2e46e893b1fc23fac7dd8fe907961f7a49dc93b07da3a7c20d8ff892773fb420d8e96910b2b141878b17101a158c4428817077604d4a3f48a39146134a310c93b127a24044a1892f043618827e4cdab094e12c42684fb987e60fc487290eb08e2439a7d0c56109a13e661ae838e9eef18ac1d188031a8e3ddc2534f9783c20c3c9c4880c9f170004138823902fa0d1411e862b074617ec7c0838f06ba36ba7c0c62b074618246b94f7b8966043a7bbc3a30396043c2218a1f10553bf62d0933c9c8b086c4804df1a4022fe414c8df11c8a3bf27b9c5610ab6130470e4f09899e158425c810e9dd7262c2534ec18d1e217270dcefd0d923bea6f8c47709023c3a6f5c98b1bd31d7c8ff4d158b6a0f9a647cc8f1ef637c41f78f80991f323c1f983ed1bd5323e6f483f11ee52c061c683970e5e3244a6046bd8d7a1ae42c4499d8eea1b6456c868e8c0318040cc4935991e500a3f8cddf09a11086353880c87b31b64372819882fb26749b187f107b23c2411d8239047a2674580817d27be3b020becfc10bf60aa4495817d00fe108401e892d06a212bc2618d148fe30f64784823b047208f47e0800101be5484937817d0c221cbc81587f1071a087c73147f19e123f0411e80df2a4205f41ec80010c221cbc815899d07461fc42d0873724de0e2c13e86a1126a10ec08484cb180a386a49ac99d1e123f04937827d0d4200041aa861107162c0411e83a307b254843f885a101be05f4397902b06a21cdc0848c050ebe110446e84a712e2513c4db492d888e0a64a4d44479f8e3f3c1f68fc887b308e45808447133e0f644968934888f111c0008fc124de383c11e80df2a4205f44ce823b04720e8c30887270e5e1cdc0cc8109021e3bac03e80df074609f46ef8e1c9e1309a44ce4ef7807646ea775c4b91cc5267611d823d04e22c049db899d0b42326c1d187f10bee36ba4cec3a3000226747754d1fa442500468f4eeb8c223ba63938dae933b0aac31a899d1a3f209c1458834927f2c5c0f083f3061d24d649a814d262a055449f88010f763e52580cd1f26c62c02760c42109b53a9e2fd8588960321ec7538d1f00ca0e8c00080df2a4201ec562898304d23f0411e823924de05f470781050c221cbc39b902b0dea2c046ad8ec1163e10ec11184c729922e0458c90a9026239ea760c21b02ea1ecc3fe94db15e53a9e43d8d1f047a08e488d8ea71f82037ca90817d158a44e45918e4d0cea2c947e080010e4e0e8c397819924de383c06f88710d8212e4084810e9d4f041468f4e8b9b0a134273bc2ff196d398e1d182a91c1e4fb40878e5d803a0592726cee505323f42723cfa1051e3a7a49ac93505822bf2722c47f1df1390e14582991ced347e68f887a9c5b04f48f04e1d821e133c5c081651c371d7c2534e178972134270ac4b90331377e1d1828702ba377a709c7b1038606dc0d94e0f86b6378e05093ec9bbf0d6c0874d1f9a3e08e406f810b1bf2088c5628b21163e2bcc4c190e9138d347e68f887b047209c41d1800124de17fc6e64dd38e4e1cbc0cc4dcd868a36be36f86f1033136a6a9086129b230ad45504d7f9de235fc7734d5b958a2bcc19589829a73460c2684d15982a2af2687cae3297d33c60fe897f050133765cb86128fbf19643ef4cd18d4246140534c6983920884268953109a52f265e4813a958305745604c5b805a163c9c448359c2a316c41a8e1698b70fb41f78e1a9887184c37f8588974b2e944c149098d621bd247ac0bb01722422472c8e511ea430a61dd4851dc524de49b837d128530de5cb8b850c252aae8b79140931f028c952490f8d6a1bd240ac5bb1ded1fc66b9860c8843547c1ec82c1126a0cac49743d992020b044c742d5840e1f2c1908b970b11030e103810f02b622ea041c24f238e056c0874007803228da000c0070106030c000803b020a45348dd809517c6488c68f40c38b32194433f8c9b244249bc2224001800e4a840618083000218ac5f182d51bfa3f4c7ee83d9005a163c1328421018e032402087f1102922f60ff81f703b11fc60618265000e4a847e9858f0106))) (q (ReplayFast.packedGroup 6 0x88c0808c05036e043a0a5c14b05160a64755489b820a0c3a34fc59f176a1a7a310c00106e62ddc310482b9292032a38fc65f25cd0ace4b7940510d2226c41582b315661c7c550482b925e1c7c4a1430f9056001c18782b6967b05942598b78870b4bcc1c28ac1802e397252bc4b509a122e65898b168d6f16d41f486b72201229e64585f70c2622ec1afc35f1172475235dd18306a105f60be828b05323aa21aec35d050514b64c591fe861f229c415830f000e00041388207165a14b43bb87270c121aec2a58c231ba114b6003882b165a09c44538001071e295c2d08c8b1b363bf4296862718e5295e0008397071e001c4158b2d04e2229c1878dd128820cfc7e08d9b2802351c3298439086638b4269878d0386072c25349859c8e0a2c14c8eb2914f0c3c003800104e2081c45387770e4e1aec6fa854b038e06ec45d48a7840e001c4158001072e071c0dd8b2d25422cf4a008351274a058c219810e9057000418788a7087a26140fc865322de4abc440820b000e37e406d92f314ae20ac4f64a57800e0004453898522de07e49578881061e194c21f821f087a09c4a008a5704a254bc57d4a57867e0c6c2688b0909a612fc4ccc4891bbd261618788a7087a000405f80c1037626149508207052e001c4f68ac11679261600088a70376030400380bf043e081c07f8297018651046c88c8a914f3a041878e970c9610fc329800700020e5c1c68a570e6e1ccc39386090c0e067435886bd0686229c4cc84db06aa26144fc4e9780023a041cb838d0e4e0e7c97f8e9684173454a9783e683f307e4105810a9b3720ac77e8d9a9d2f0c3c003843d0ca627b49508d1516793a0618786530c9609c41038001072e1c9c30486070d76152c726cd73068938063bb83969beb4bfc1878007000209c410383970eee1c9c35d8c4e9a3f000c1f44c61852e25240ca430f861e001c95e82710d761842187c0071016347ca0f92bd000209c49d282071056038c1878c610e0a0d540f283450eea152c12880170f6a48941ec8840861f001c4058d1f283e4e9441580e3061d377e10f81d69ba3001c9d28d9b904e0a6433b4d91840e1c9c39793e115f5347e00392bd0c2209c4a0f8d1f0d771aec0004d1f800e4e949508b3d800e209c14592f510691aee393872f0d752bee2a588ba94434ecc16e4047808e2cd235dc20706363f040cc4081a6f207dc0404297820e03fc08741e59b222b3a071d37922de37e410f808195fe15f445d4047856a2aa2003c00101c60a5c0f2804724d6001c040803b144200f491181f703fe488435d839694431ddc51087270a910a5e02380e3052e079602380e303ca246214bd26b052e011c91094011a3e4a84415c82b05320a3c723814b07e237d2510c62b0746281630387770c121c9c4ffc6bd033124b61d1915100b62f0a003c017000d19de57d8dd107e63c0a041c0c101050e4e1c985398a7614e4241927e88434b7c087430f872e000215fc2bd033108b63ba88b0808f000411687270e5e17ec0718047057e4fb400b8dde857f038c000822d0e5e1c9c02386090bf60e8c31581990d7a398c1a588a70e66383c1aa838b1cc60e8c31581990d7a44e4071834b13f20afc14b8085227e2f0c3da8840857f398c07183a30c56066431c80ef01be535c3e3854b1b36003c97f87b526c224b47269119144219dc7cb4047800208b4393872f1c1e038c1d1932b123215d40b980df0332011c1c6891f1b3637e2023c0e312324cac0b98001045a1c9c39783a3033203bc2d08575057e21c439987371c1e0d541c584210d861ad41a08549227e2f0c59e804725fe1ed41878b172232078446e880d00e647f49ac442181c6246406f83a303320d2c2108d9b16791086071891901be0e8c0cc80ef057e1084191810f0446284c0838985934e02ec28b8e00928334ac70544218a9244fc5e186c125fe1ed4254830f223210840f047c787462e8a15fc9f9057e2b3a15ec6bf09a108b60008e0f0bf6038c1c7839706ba18443098c8b0c56167c74087c7057a24bc4a1822d125e240419a89850696250433a8fd0930b1dec4588341114f152459e47c781c600047078397071e0d743088c8b1d0217ec77e80e3143218446458001072e0e8c4c282210f8e0a5c0428439009e209c14c88a70d7e27fa453c0e30c2202143098297104e0a6421c8a190b3e15e464588a70d6627fe489895b142203cc50648a7868222bc36090b709822abc45389fe930b038c0008373142628143bd8984940b038c509862b00020dcc50288b1130b285c4fc898512b52816071876d122627e44ad8a0525a60a5a740c62b0746037c10f810f1882093c19186530331398e31583a30ef61ac40cc4ddf874618ac3048ba29b9f145c4d34dc79b5e0d226cdd20b02120c8c0874bc38a96093a5d1c1990a961af412747df8fbe3a5257dcef51df60fc46e742a78636066213fc319021d05f61538f9a82973a5c1478f9c81c705f40a58239047a2bec88d827f2446038c000838f236a453489c84da95f709fc0be8239047a00041c786071f02366a51bc47d17f124ee5fc8481243920ae6e3828b1c8e50646e246bba672075a13fc17d029608f491181ff0c560e8c13f877729821f2c880427f82fa052c35d922300b6038c0fb81ff24d648841d1800104fe0e5a384cacd15f6263235dc00102fa) (q (ReplayFast.packedGroup 6 0x17940ac820704e20cfc193807901521dec1b980ef04a6000421e843f01fe041c32592a12802200483282731c1e17ec2ff839b0b720a7c14b8bb1033217743f0814f22e61a8c0f087ff06222ae20acc10500f3040c3bd85e500f249ac3f88159255e45bc138864b067e1f9400c88811601056603e807b00ca01e43f8926b02061dec2f28001087a10fc325810926c60404145880d064e0cfc774838f072e061c3c6814f06420a6445986eb095633442658e130fd213fc0ac8b1f158a2bcc4c181330f79056646e815912e226b4569480d8ef617944b786d70b032e5c5d84079a6f2040c2f2864b00f209c419f8ee9072e038e70c80e280f309a403c43cb8d66059203cce0f02024de4084810f26c6040c21e828b00f6455c21f85fb0ef61794361863904a6000403c8bb1114608f411c902b22e611b47c08caf170205940868397032e22148b988dd15920f2c29b8f430b023cea400c20724d6194c1058727114d082e1038c4f27ee2bea081c20b020649ac21f80ff020e194c3258801191620341cb4801840e2002406c0bf03760304061427b83a609ea105c20b0ca610fc21e865103f2192c13884d310021344a00916f068a0e5c47589991aad2006393854b109d082e134820a8fe3000464b92fb17bd082e08081090c96194c21f843d00f6040c9359401040e1f9412084d10416058c35f8ad51aae0b54087819922024c1c4bf91d48fcb081c128952f189d12ae03e807b2342029c75a410386e6000413993791c1e200405492f50bfe0a7c21f82390fc21f943ff886f020612ac135832725420004315843f0ca60a5ca6b8199029e4194a6d897d160650145824103a5ea037c04c85fb00fa040c3f8480189562004a13880c909f3a2c880480d8ca6192c2fd937906ba2bfc0cc8df9068a0e5c30486bc900309a425545dd88da200a255c5dd04e2200406f82390c5610fc03e85dd0bf6383c9bc80010ca64d84a6b81091762043c89c83211f4e411c817949905e612ac4b9480180f601e61ae93790ca6192c0848c4f03320c8c03c45dd8bba2eda3fdd4410689011e70f8e2f008e38a207ec10301f91b463e5911c8d6f05549c393148d5b02849eb4621aa3613422dcc35505b6160c31d44df8cbe3baa255cad115ba0ab455c440181420a1a1c2c76f0da103f607e820f0d410c7625b8436861f026c21b41e1901a2c5c0f093dd0297203458b83ef03c1001e5cb860e800300042cc800702960ace5e6820719362b8a0bec0411119052e0038d230001011e9d684df26a5001e3288001800e000415b889b008d01e69798e0f26f2036c08740478002001c187820d26064bcc0a589ec800301e4187892b008e05f403c830f000e00043938207193e3f04159814b16590b3e3da92da8567016410bc7770d6e0662105d18318a105f603c8007165a0c3c03c8007193e052c0be937b061e0164000800700f2081c0238653041610e41598b2a82fb0c3c03c8007193e322c0038079061e4d8c10380470ca600040be814b076e0164105938f0872130c3104079861e041403c8fc1061e01f40238001042e1ddc39987370e4e4d8418e8207087e01f49b0810103320b3c7e4811919a90c767e08777087e0c3c08080010e4e1cdc399820703320b3c0db8fc8842f01e47e0830f008e001c000821706ba4bcc707937901b610fc32982cf8332042470b810e842f000410b8396856b0e7c03e8109020210f421f84d1063a25fc053810f1166385c8d34217808e194c023821f087a01e47e0830f00fa01ec0008101087e134410391a11d6a043c0538e171166469c1c74079808e1dec10b86df00f20004393820702e7192c0cc4079842e1b7c375833f008e1dec187807b000e00041c78397043e05cc082807882e710041cf835d050a0d5457f8199003a1e340b98b3c80f30c3c0008047042e0e3c1cf8397043e10f4145814b030e1b7c375833f0ef601f4080864b1b9a469c1ac88b319a2083c03c8ac485171dec03d820a82970c3c9b1814a842f011c3bd830f00f6001c000896f0e66011c003830f00f61dec4b786d700020e3c2008904808f001c6ba80070516011c187807b00021844397873312dd011e003828b283e0c3c03e85b9067e011c111843b061e000400384c7098a0efc403814b06ba4de41c28dae83cb2e5c3064047800e0a2c0f2833f064e5134187807d0b72019400086eb056a04240809361231a011c2658b0716862cec57e9537261e26b435682170f661edc5a58801109e21ac39382cf0956154c588844b0a0225fc27c8b40808f0a2c375830f000201f400384c3008e261455291a1071601dc9488bfb16fa04743fd817d08f611d46d04aa58002021c1c68df1073e25fc7bd498580fa0e5c1c791a103ae0e7c5be45b9861e04142dc496fa4821bd435a8250928702fc8e542b5861e019400382b5155a50e4552435d8c060d72405c15b068916e6003880a8643047c648431d92fe057408742998e1e505a145c0071aea0c3c9b1800705160004308872f283e1c9c44d830f02120404187807b1f82001c10381990532152c21d82511cce0c8c0878cf1029726140be83ed02950a667e08199000e152c12883211a710a3e5cb871080f31fec7218e8f051e01e2145c0010c221c9c399872f061e3f04003941f03ca0d141d08199063a1afc2dc831726c60c3c00088dd09a2) (ReplayFast.packedGroup 6 0x260ea398a6a8d7f1afc26448ffa53a29aa0bfca3914b6297c0bf8a648fff092c3f0c2070a951b36a0a8d568a0729ac52186cd14d9082e52e817392ca01bc4f340e38a2250ea03cc98913050186328850311fe018430486070eee05cc105807901de10f432581071756038c935863b0ffe1c1400787c681c7192c95086090c0e1ddc00092f528be1f84a0a8bb101c63eac7d78b2d0b7630dc20c8fb0965b1ddc145824a935b403c1f98e0c8d57041c6958c608a07194447f8502810735cc91640618ca205cc03c800111fe4a84030937925ea026406f8503020e535c64590650cfa26b462080828a07082c000863901de535c281406182e64a8447f820b00f2000431c80ef24d62cb43f0843d0ca6192c08380ff1916384459d90650d56013c1f38a1f096a0e7497f878d172e0184383871096770004a5c8b2da82a140a47fc10502e7082c000863901de108447f8651165a1824a6b850302e644dc9f68df900224b343fa906482e72cb430488ff0ca210fc10584210bf6192c03c819d0e0a1ac435e8172965b23fc328820b084217ec0008b5b165a52e4a6b906491ff2cec3048777041610842fd80790c96015c59e87050f8e23fa59ed30327d92cee328820b084217ec2558079087e194c32581090202184c645859f26060a1c905888509a222c41b3888722ba043a596c20b00023aec21085fb0c261684824843d22ae2cae20d904c962f12a45ff4b1183b6077401e91c69617063427b4b079fb6392412f90dc960b3a7414a8f9e96030a741488eb0957316e44db497d86f626da355c43d07c501860308c7925fe1e34355436ba5864e7a0c5c36f031632441b54393a04a3bbc1498fda85a30454168435f831a540215fc01d2549082e1c9820b19160afc3bd865100f200044be843d0c964a84103835f15721bd40cc859f02052ae635a86b307c64194a328a0a86bf082c1c982070c960afc3bd80790dbe322c0cc810306be457414b48a78b3e33a4453497d820a0e4a353c6a720ed0e4e105897d0726082c64580790216037406f824c914f040c1ec46ab831247520d9c5cf03650e4e032820b19160afc3bd865100f2000421e843f0c964d8c08081092606399c25592a50d562e5c0cc861325c2167c4f686f5064e2ae400088a7029e159408781bf07251aae03c82bf0ef61d5435a854884171aac30482bf0e4e181c731877b0c96041c116820a8d5718243038733057e1dec328864b09563ba4484434981ae4c5a15fc43f0d56168408183490c960e8432982be8d572c04355865100f22c0e06b834b262d2c06355865100f2000421e8a0b280241924c8c7770c0e182439383a10c9627fa457c65f0d2d1a9e71583f120c50d2603c88af0d561944077843f069200048228fa71c4200ac98b84d109521a9c89f903c82e70d243bb8079115e00040778e21262e41147d3802b1982134425486a7207a12d40b94505806e39d219bc50516020cdc4c84b0195a20cec4b84afd8c56523a579d03b207e10648214ad59d923ed414990168d57041432586aa95674a942b246ab8212040432984ab00f24c0c35585750aee2acc56a926b24f52b5635692e1021e0c8c0cc4ab380f2482a355c43d00f24c0c95293630ca610fc255800102060664559933d09a21afc3554ab9a0da0fb475f841b20c12ace39b8564955b16646074aa5873e043a4f6c0011d7a3eac149900e93af00ac8cc48eb91d613424d6c67d030e0a824ccc0291969262619d8b22930b180c0cc497d843e0e5a453c983163e26b4592489b8b461fd2446c0031a9e043a442c3a102c61afc087886f86ce0662427c3a102c630448c1480da0a2388c1f990488a073ea48288e2304be140a3ffc91f0bf64bd404c86130536528a1cdc24105150a86592837d161505667638ebd07da3afa071c0010522383480b9011060a09d203cc0e30ca24a84406815900f203bc31c8253000210f4a0090650542517c3ff8291109d0a8600081590ca2038c950843d2802419432980ff0c96203410385fb25ea0e6c5d894b9047a0a84880484f80024194a2f942b202238342c89388901b19440ac807901de18e4129800129ae140a400cf370612414a3ffcdf71f5a316c7d545039f524144711904b0b2200ac28147f1984e231a190c65104e1038e0ac807901de18e4129800103f2108421e864b0ca2194c2fd94010fe21ffc0718321100241942d08b5b26c235cc008823d25e5200696694b90e0a18242a58d728fff10f4a0086530ca2192c000824105162d6c83294b88fe33ea475d90512096388c2c880270a050566082826902b2179403c82b5084217ec255877b0d8601ec1298001087a4d8c5d8880d280249047c087f1224252e43ff8fb31f5a0fb47d547ff80020a747638ebd196e3afa3f8cfa920a241248298e7720951f860008c97052231722eec0011f4e0a4480545b987020e0c4eb4321868a0c82210c001084216e414e82951f2516e6000902c864301e4190415984d20562255d3790fe11086000900c82b301e4082815904720c8689c82b5800240e475c829d1f4d05660828207087a50049b186530c9610fc03d815904820a2c15e8b970332184c19084d3056a13444c491d48643081c080810919e21082145c6070c1203344ff4159840e00041288c4f0aea16ec6458703186e22cc2b241038e4e17dc30940798206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a476c4b4980723182465c8cb163d239e2f588e68b9717342e58b489983172c50a4879a81a21e423e9116939f10ec4e74bdb88562f6c7334cb78eea1ce24ffc3a113fd32d67468fab08363eba657d50d248d327e27784a6992f48848fa954098e731cc4f34c11807230422f5c57d0aee17aa639ca55065e2592636d519141d1416019850498c300c401a8e7e8513061c1444669a96e19a44634c5da48e54348c04669a72216d42578668895712ac6e984208e7b187c39e4c5b8b3232fa2f4c5e92921314675e802f1e71308e7638fb3053a4142608c0331d19303e84f90a307da427203cc0791415172e2e585c7142d2ffe87d847f21ed001e2cf8729000d2f7e4308fa490ef15d4a7b42af90ee015c37d80df055d2f4e2c18d02972701840424b83a0be41bc20d8ec896fb2df45c18fe7083a3a525c1c41908363a725bece991fc6107c7fb46d98db22e5c91a4b79a07e3ae420d903a969707d40ea43cd86060f324ccc2ff1af116e623c899884df09bc5b043fb8b720fea59dc5f916752d1e3038f8081030aa40404861806e2182025c02f00952d0e0009458960700044f3429f80020a7a165c00105950b1e00082c6858b00041624afd80724c6244bc5bb033100861d4802085830b0444b401f8752007a439c76f10e529961c59512946f018422045ef80c217ba4f0c3a1170503ee01a80fa8bd317d42f449dd9e323cbc1498e7893ab0c0c1828f6291ff23fc4f3493ba0be3eac1848f389197145c28a89dc9153056c192486f8f0620441dd47eb88e628dc87a46d18ef6192436846cb99b22b12336c66d286e2312355c339166d193628a8ad28bcb0d7c08745818246043a2a8c77b0de915361038b7c8157107405544598ed219d4365443f840e043a144c0a105110c4690e893b21e22fe2156c75f171105fe12b900281af1db422c855480c305fc03083110c960e6a030c0610559032e3048777220203346c2406182fe032c06b806113ce10f62f2818d840e1ddc30486071a1624220bfc17f01ae018421e818d055b10fc03082ad12c910f611c89e6831b05fc454817f0ef610fc31583a30196018421e95211762221c81588b114ce29745368a5f14c62954465855082ff19440bf843f019601840c6827106210ab65338a55055a29aa0c6cc8b040e49ec98e8101020a04240c6419587da42fa0bfc17f0bca06548fd450382120404087417f8622081c3bd80cb191605fc11f86b50b0225ba0bfc25100ae09c2065c17f01960c44325834507371ddc103839a86b70d6c0cc417f81960c440bf823d2a423e020bfc061087e299c03080cb087a081c32586090c0e1ac46d7819d0e0605fa065c0cb062208ec06f926b054609ac134843d2802081c06b80610c7203bc52e952116b6184c83288270b160b1c3f587d1046650a467b8bd3191d032e03080cb0622140c21e843f04820c6c18982692802081c06b80ef0ca6192c708871f172e16245ad858b09a2134c6ab846d091207845214503868a032e030831114ba0cfc645825100be0c4406e8b79001e4d84325877b04d609a421e9401040e018447286df0196087c281454b91e22a52145c3a10eee0a2a281c3fb148504ce094813287f72e4c536418d94ce29ac5a3896500fa01ec03293011a82053c094810f16f214f44bf818d148647044f085028623035c03089e68563209c647830311c905ce329886f123d035e129817315fa035c3268b0281af19441fd80ff020e2bf42a6877706220e84304860705161af406b93170a96091c0ce83190e060ac435543fb8ca20fea38dcc4104990fee57e92af087a500421f81730a9a1ddc18883a100c21824303828b0d7a30dc2a58247033a1c0c39394ad1686297438d88e514be29944ea89d107f614042e6910c95fb10fc1298afd087a05cc188854d04a6500430486070d7a0674268834b1eb91536325854c955b02fc060802289b3293c56884d912c522a62cc8da8910b038c544454d84a615340b98aac8a9b05cc2a682531605153621f8253260605cc08081090622194c645927b24d65484143888509a107a61ac87be82e705cc32483110d6a0e840f4854d02e6176c2f08d7283d305cc18881958bc21ad43bd83a119b905ce18881e90d6a0e842a6825300c2182421e864b045a2e140ce87270e421bfc3818887116635cc0ca940111520c641238b4b07822d0c35581729687087c5a14b4b9486210452e417384a629747de817301552d0e15880ff22590ac6085810f0182471a13fc1dd135506561d09303292a0424082810100ae2c440ca827e83d32d0c21f831100c2192c1588b4b043e259453381e914d92d2e06f810b17c62d2a158c061062210fc5a1877b0d6a0e845cb8b5b087a50045bb864b1916094c12682b10196087c4b28a6703d3290c52e89ab00de07a2065c0dd002e003c7088c410216032c147c189051d2de61cb8c6d071d2dde8328a5c96870c441299303021204045a18b4b8ef60e84935862b048a22c470893ed247e0d9c13f88869687094c645927a96834d8c952906c94e3292446e8a708e77139c2994311887e094c030896514aa2974533832f02aa05cc42a928b0f661cec3fe8310967b05844a1428f84020e740c3828e9677168430987f50e0600445e04b2d965a2cec7ee825b1c952cee12e82671bf92cb68518fc504be38d24c4cf47072d) (ReplayFast.packedGroup 6 0x1c844ff429f81760a7a0e5c1fd169506fe0e581bf021d0296042810501490c460e381bb021d0bc642e926e857334e478c411f823e1602137c0070c2108ae6a18fa6841b3cdc824905310c240c209ec319179d02963009363010a0ae421d9303172604f42f584130456461ca4a80a509e209bc1a0855b0dce13148ff820c84df021415c843b26062e4c09e85eb082608ac8c380a50212040427883a1098a37a42ad826f0dce08361068a0f04ab0c445fc847f0fd508361068c1504aa4802106cac719ba1d4209ec3350572157c052813d066a0ae42af8085014a08345c982f115b21b9439087e111810bc6267834b05e10cd619a83410572156c2af8085260610ec90592410f010cd604282b926060834052855f06c20d2c26283350ab610ec18982af141623744fe8a0107920edc77a92a521ce1074871436185e2243c26743358572156c04280a509e20d2c26283a102120404106831306320abc281887904b248045be84ef08c90ae615c820d010a0294265826f1c720bc619a918285730294269808505721bac265949506c21b8c09ec5490e42482c2db813d18dd0ae605284cb09e22e4c1788aa7172613c415c80a5010a083446e86fb066b0e840b18adf1aad0bc605284d31b562e4c17883410dea1dd460b920a85e30e8c05284d31b56132c0428109020208345c981631aae140c33691830de2502415642af958e237458c40a589f2131c0524263866a256a052c4f917261abc34888e7014a1bec35780a5292a44cc27c86910d161a4c27880850f860424080820d07460abc897920b0afa130c24a8ba903660d9c38886690af6098c1c882f120fa281c1bc825918fd098e365833504c6155c4af47df840e374a357c0a51c7213e43e19495014a2e4c27880850202083442e84c30fbe2a9c35782b88ea71d843a986f48d5f23748d182dd05b2129c2bc86af073e2e1455247df814a13e43e184c3110e02140808b9307460abc678920b0eea15d4552457b958a15ec13189f4814b13e43ef8085020202945c986c509e102963458693074244bc1229151014a48d23efcb93041a021408084f9260611043ef86ed0b5a273c21b47df972613e43e186b5098654b43ef8c1724f51f7e04284f90d6a1f0c5c993cf001e4c0c2208101041a217421b92970212130ca96894d22a1098e1c8826304aa3cac7ee8d970fbd15ee1c8844713f2303c2bd82591b2e3b8a334c1890cd1253664b89e10326543433483968f874c0c27c86f30de21bac2788b93068211041d0820d06261f0c55388dd05711f0e910954119e24b0c9b645578aae253215cc2b913f113e6042834b260613e421d855b0f030cdc9528751a1521f0c63084191db9172e2e58cc08af715ec7b046698a4e377a27cc34b010a2e4c27886c51f8249bc2688109020208342208437192e491c42793070e1e064c27c85490a4a1e02178cf611f9e0bc4840455792ae25642ab8960866b0cd4a93460d8b3e2e5c390860c8bfb000412c928289e34c0c278440f8bfa103a318c2070ea113c62788601807a4f3a278d36309e1175e79c846f1e7d0d861d081632306140c82b866d06c230246ab44f18c0213c4371897317262b64390854915b21cc439086e5116223043188ab289e325cc3008085021204045c984f112ee2b1c46394b70ab645f426584af0bae17ac2d68c27086d175e42e820715b610da278c5d706810ab627882ac8baf2e4c33485990bad19a63008b9315ba0e84a4a8601010a04240808b930de22d0446394b70cd245f456d8a02968302141d0897317262d0421d84cb02c6140c5c18bdb178213bc6ab4b83996a138c5c18309158d2d068be8ab295bf19b4281497392e6021430084c3098e1a4c348810117262a962208c1726fa50749c7843692e72e4c62d94950c02131c2618085021204045c9844112e62a9442e8437040e17e45e08adf036613ac64f4adf8c022a945c98add90ba221c1168610954b0d040428601098e25cc3788b93088204044e78a03886e5504318927a939f2f0421692c3116125e679d8d4f20cd25ce30084c709862e4c02c94972a6a54ac1f48c172a5a0d041d08849970a1592300c6012596180404284d308764a946bc460190924d3c4248979092a525489983471726461c4b983370c0125ce4b9905d28f63b1a4bcc849092a02144e7856490e7048c08f8aa505b521269b18b93230e21cc1a3897712e63b1c82e8c5108da02148368b411782107c21d930709a212a4424497799d63e9c79a8309208d21261a3897320ba3ecc83d8f43208a41cc4bc8657185648ac424897692e72b444b989fb0b922b7a439cb93230e02144e7856509c62e0c65a906d0ab60c2456886c912e621ca4e7cbdb1782273c95249738b9a280a439c9fb15be25cc56e85c910e650126cdc5fd082925ee181897a9b0b0cd44b2497b85e240c2194c335065225ea6bcc34b066e2de215ccacf05722a825ffc7750de921e6a06887917fd18067d38f3505e240ba2fec5fd0c0135ce7e0926f0d8905de096817698a3314401b80331cf133ae6758f1905fe3d126a7c3091f5934e61838fb49a073f045c24cd999b23eca56ccdc125d1296656c915d0b510cde19b895b14b2285a678c057294233a64588bc2900320047d44cdd866a261a66ccf43061241ea372c3a10d6a2e5a36cc6e50db13346099927c98c3)) (q (ReplayFast.packedGroup 6 0x26164c28ef89c8300047204f7ba0920a7475e49e586ee27927bcd1c703b527161c0837513892c566bc818527450e0e1ba838316293b5e0a0813f00450dbe16e836f05b532d60ec8183031211aa64fcf552142068c76b49b18a1a26c2591cb23193e32d46154ead853a51a414884191d593dde05b89229e4717ec79192909ebb392ca868c969e8f3ec414890129d6f350c74649f78c0606624d1c8e715822f021bdc9a313c60dec4fb4e419f6a414c14e8ec882470b7416d812323f125f655f897d148533063bc85211d6d2ebe0008a4291cf540c4738bc095db2bb45d78ae685df0bbc7d24b0196020e4a226ca4114962924526844d147d0eb666083ad16f91ae62bf86b91f4531ae897915095432a847208acc854b0a944eacf5d13aa31ac78f49d585f60be479642a5854a27547e883071e392b6e3a68ada9e5f3d1c7974f5d85fa0bdc17f8f7097d32fa48ec4f4d8ede18fa7a3cf471e8a0be48294f4785f60c0479b4f2fa072411c1838f349e373db47ed830921bd029e0c280a693a7274c16d4f038bee0e7c8aa818b13a70e8418b8b969377140428b89ba93a30c246fb467193a64ac44e844ad8d52055c33884ac9dfb1de406694429df741c47a0847920f13bbe6e98c169dd7231c5634e0d88fe3832774d0cf21ba0fb48644c15802650b2589cc1516263fac2c68fe88cdb12cc258866c9dbb00c4a184359862e0d640cc4ecd840e140a5acc39f05b10eb618282eb07592d5e5ab85c916b107c66688ac683ab07c40ea4eb38b2221f2758c26901492f965f291ec92b3256475e4eab93fe0d02754c1a1060e26da038c02b00e13a6671493a49ccb43b488683ed21f9396ea13834a997f09ac65f4e519cb639941f68e509d2f1fe43054e8f848a0d02745d40111c93a06a5990769cff3b3420e908a86a713041a94a2b8e421ca4515432f865e01d273bc313035306a46684def9bde3d02736c26504b2381a72fd16f117539762ad82549cab099412c8dfe9bdf37bc0788e84875f0ebc8664b2b9d762cac8244e53a0b2417c238905a8587282c16189389c97488492395409c9352bc23994b49c8f10b42b24e438a3a14444ed4e41a39e2b3a71ec33f2749113e8ec80f1089d38e67d5905d04be3892705c0e904a122e6a5b8ac685db0bb44bd8fa48233382ca078119022f045c14b41e191720782716ccd115892c8691080df0bdd0b0e1618b209c534884a004e0d88f63d926fecf7108fa43326fac251067e09326f8cfb120ee097c7154641813e4a921c2c5c70c824a041c24365862a0c5c1b2839d021d330692491291982106c1d782f3210d18de31b81989bcb039492a4dd1972e521c0cc4dcba692160241ec74f107908de67b8595046e4d245fa47a18e9a1e821fad23d11650afe23191ff057e0fd24c0caa7060a209a275c4eb130137061b38ac49b532b34a298ace9b43424c20d8ed4875f0ebc7794d97898a0d2a6c2c1c50372043a6bcc01126e118de3f086369a9f16bc5c24d4b8b2a4e0c11b4d3990ea467a678c0cd0e7133067e9908505e643321b2c10f06ca155a630c1a11e21305658985950b2243ea226c50708992c8e60a8b2318c132d612f8be88f3719dc4138aa7106a022c2ca879a993f476460a825f17f131fe00c8d7a98c7262c9024a35a62628d2615d115185531867f28fea985743cc23890fa982b4014a678fe697f3445c87b847522212fa67368e5308e239625d7c50115c9265620e841f218925164ca8a1b00d225125a0c74d16812e4e85e8f6c970743dc788841b22192d2e9598af0968b062427b4b418eaa1d741ad4aed8a22141c5764b2388f611bc80040f5816e03d256fce7d08363da256ec41b1f0d2b6e3aa875d0ec20d6a439c87305b917962fc842f0bc92ade6e282671d3d2ace0e088fa954f397c88290eb07e243ea301c60306c62ebc17044fd8e0e13f2196cac715ee0cb459b4aa5934e02dc4894925924a02dc4d840b5843a02d2503c49d26dd280e219804e9403416c71583ef20c5027604e8be893fb046c3df45b98d9216342dc457d87c60f942be8d4a93eb13141f249cf883e38f246fd03b11b33ae420f90428cfb19f452e48cf91be233c46c488f91ea223a4c9c4b1171d26160788e549307000498e4981885e043a4b9c155257125863f589e68d970d8c365495f8986137c1a949599d8e0fcc6e4430f812a0c3a4abc00114b9253675c900b052a40e2485d483141518ee9b289850c75237e85788df1c6d239e04f810e8fd71fac50c48c1959a263419c8b4490f326ac05b891c90c3125c29d47eb870627e23e1c99306fa26023cace41061237923c0c98b08c50ca600783e884c70ca413189f48e231cc430846fb9306279a36ed2150dba47d2378cdc9015e38a2371c0bb0172242a365c6030e211abe3f0871a897b12f46f446938bba40e2345c1cf01911a1e96484368d030184221457b8d02372a278d12109e215ec82946819dc6097c748466d855a043a334c8750b11180639986128bd7350c6fb422b845640ea2d1cc411559160634385670d010cbe3ca813686530ca44b8832f156d127e2d1849e86df048c1b742a5854a3f122bdc2ff1f51155e08f82de89f3290c6c289e689e3448481c4465892a14ea1c8cb230b922c821bccfe721f20bcc84643679e36318a1b0c3611df2069473f4361834e06847bc43358e52) (q (ReplayFast.packedGroup 6 0x378c27f8b850c2e3f0492f842d0ce22caa6f1d14b010e290c1d684d109124eec6ab4dcd868a202c03086110e4e1cbc8c68239047e0c6c6f18a8c9b8339fc20f84191d9d35564058223291a01843088779087621dc0858e5f1f36190418987270e021c940fd8565075a2eba546c1990636313a545ca8b0b8e2a32510d48d1cbd202e00a804101fe041c08c8051021e02fc4054941839a250200ac0150de62882691ce7d1aaa3a4a510c01500c2348a500c353099d27de0008a6690570004500436f8e8a4f4213ac5c714a1048ea2e8dae802b0054189801500c2048c43888771441048e4158015068a018430888710eea048c15586df13ed00564158367002a0cfc1b7825300c208e471c831b175e09d4308806106ce2ebc79987250e5a37446e04275962603bca5b8275158e351c253401590560dbc00a834500c218441b384411b9a4e94277c2b109dd37367ae863506a21acc2618b85155f351c573436f905601842d081fb10e24cac2fb8aaf06260dba557c82b00c207eca3c8aaf067e18442d095211c72496c7994aaf8bee3732470c21b12e120ae030918d10562abc308872f0e4e238418d8dd31bc718dca3c8d919f82391a470c06110e24634415916f1bbe2abc470801700324bcc6b1898890572abc030918d04a603bc07f81070c221cbc3938d9128820cfc18d83111056374c6e88c9b1f82010c2c594b71cde09d26e0d2a109dd3646470800f1b212abe5578239068a018430887271bc62c82557c23b00c208e400a8aaf088107c6a5b81f0955f037c0308611020e21c443992210c6a383c48f8dd3052e4bc41a28d2b07952aae007936091c31d8c12885bb1ddd005647080151f7a0184308877910ee10ec1118aab1f36397ca0085f7062607ec5578dc09f7b0184438843b044603fc9509401056241945628cd1062621ca00ac06111c221dc438843b0446094c07780df0472005462c858b280221cc1a28367098a131c6f48e5d04ea000452448e180c210ec308872f0e4e21dc11188e11f375234030916f0c6e0c6c45d48e180c210ec308872f0e4e238431b8f3986361b7c1a248e1887650049508b1301fe0184308918d0e4e21c4111825301de08e44398345098a131c6d786df057e3f046818cd104e9220e4708a668bd74624260888284eb41947cd85eb28d6350c13a90549c2b157c70a4ea99cba129c5a54e39a2560d9c5214de3855636ba385c5170e1535ce2ad94b6882f271420b897c9abb0954586cb0d13c9323e2598de894af36bc52b46cb8f961b2c0cc4ab995723ce22e5c00112c90ac600082b114b90e461c885cb14152e0e6f1842096eb16d41f44895912a38e238bcb83263e1c5a279c437014613cc1ce4b5781c228da557cc8f11ca2a9c75486768d9f171c3674a9fa9622dd45ab4a5b80c235ca4f2d04f2092106482649a5955e2a7c529472b8e561c8c1ce49a19aba45c2442c3fb06ce22121bdc37b134a27944d04885a45225f21bbc37714b50da64c4836881c7038c44244f389e6105260dc57518353eee56d84be9f3f0d4472542b18562290a55ccf4307e637821fdc3fb15712bb652e8381138d0de67cf837907e62bb255ccab914853ebe50f84369f5b209c41a82930ced3e8e467882705fe2a9a20bca5b06ee26aa11bc2f3046d04960928416931b01844c6460d8eaa1d2c30649c5938a25f2277d0651c59105e05184ef082d3e864728a5c93634ca4844417f9cda05fa385c9b1152913d699491f5050e1c2c27a4f9fa006445c17990968723094c1c8485f8b42183c64d887726c217e4007885e99e3184443b8cf0931b464c08543918b960e4249ec98d043224f272ac52703b92636718898c882313bc20848959caa225247bc8f71f56164482e4f9da02a3eca7cdcfb31a8641727cbc00114d53cce7918420839303240e488fa85d70bac7994cb58b3e32d27c9c2391ae927464e88e2e9f1733444114ab9a36e2ae2360c8770d82001a7c0cfc11aea0e8c0cc4e7187420c6c0034e6fa2563342722cb4523a938c610e8e449923331c0a4497b9e6e25ec7d44b5996b232422f5c5eb1c49038e071851b1539382ea6485f92742104a5a5c00114c12ace06480411565208e5a58fab1e72208c8194b4b9a862d2c7da4d03918e340c12a4e0788f611bc83a4143836e050a65ac8710d3930ae2cf8e110d312f7e65a84a696d73c446eb825f1d3926961c08375134922be2cf88ae9697350c5ef8f1895e3382c21b4637972e18da577d0b105e641fa576ce071ce20bcc71845018a022d2a575c53f0a8615145b5417f82fe39ba204c7d9081105260208148937b1f8412849bb937626f2280d2b30a022bba44bc24b2916475c44b4ae784aa2b1a55dd07108ea41e2288c51115ce146c57845118a22145457547bd95762bb457387bd12e92fe66158bf89ef71cc456c4147828e2f027b9d1390ea12b7e56f8f6493bb00044ee41738c9605ca685c6071a1531e663c820280a3080402840b5800202d2784d2f705492f969cd8be4940f1b9c50347c98ef2510a0f4c74b03d10e0e1c191c0810307fc04045ad898e3dca1e7c3ab079d020e2d680828c373c246d5429b817e0a6a0f9c3a70f9105ce100817280a307cc02841e98eae07a230cc6190c361f32582cf7b1f552c06152913d223d0e4e5808b0507252536000894c834f327c0d381a51cf5) (ReplayFast.packedGroup 6 0x374c19188e681db1584297950303b5035660a8bfa80bb23c43bc852f01aa03b408b8119039a06dc21d8561229604fc1a283a1069601740a1801701b604f202ec3a1002601f40a086370216133c5c4805c82870e84951815b021e22042818ed70c6e133c02ecc1b00ba355a08cc119008202fc1a283a102b60a5a08cc43b0ac214bc0ed912d1e7617ba08bc0ed01aa15843bc852f098e1bac67f81190e721d6c08b81db162245ba08cc0ed0876131406a84c719fe0f944788ded0ac214bc5328d790dd601848a58197039a4fb44388d0702320d040be803d0202081c0a1417d83f2005208cc6f30dd603bc19f80a516fa04647d68aa70f360de41798dc082332c645918a0a81db03548a5852f040e03b408c84c70dbe324485c8dd3027f3f042b2411981da08140fe852f01aa081c2b0811903b6010464880c70406130409e8ac0823334a40fe852f040e15840e6834b068a348ca2040ed81da131c06a8119116e09041a2411981da131c24e813f0282158406a852f040e04642228de5179e043c0db883d00c610da08cc64b05160d12076c0d5040e03b43758c1b196a2ed488040ed81aa33fc96d8d7902fa04648a5820711e21de407687570e021bfc4fe828724221bfc38087570eaa15843bc852f0e261c9c68284ab046e44042de8be90ac908de6828877088a08dc13a833f17f109d61d6871715a209d452240ed99fe35e408c852f040e15843bc8739036e4fb4087839d088a03b432586070c1228147318344873b488421a8a8c82fb07346488ab3093a1d6c3e44119873e2acc6a440d58ef2046432586070c12035408d8b59074227fc38289fc81ab046403086090c0e192c21c80d51a52452c2b087790a5e05f4201849d0e661c840ef839d03b5100e3bc914b01aa34a408c80610872192c0be86090c0e14bc201872713fe3dca201d2f10ac214bc0ed911f1706290a0bec17b039a010464880c70406130424e917907ca447c5d7906504e227ea08cc0d51a52452c3bc852f080e05f420181cd07321ce43d0875b0e0a27f45dd8117223e04642368fc5213a38d461790a282fb035420388771a52452c2b087790a5e0dcc1cc87390f421d6c38289fd1f6e109c260814114860004226817d1a3e0464a4c8ac4823344e419281191aa9113658a8751115244e2213d14b099e045c8c18f72880f127465a440381aa452c29784050002100a202d31d0ea1100e8a5856481ab1de406a8d050db607ce1038b9681ab03543938733036e073426385610a5e29946bc93ed19fe13148a588f10ef21bd43a986b517022dd410281f308063eb47d1844c8807356c3a840d58a5e1de42018207172e341437a859f01a9100e36b87a081ab1bd45cb80070c96035208bc17d0292045c64843cf967a42e21ccc75d0eca001c41e41f397f6140c60a417b84a602941a440d5893a1c841ad8ba9099d00364b1821b0ee2153c36188d311a212a435481571f72294498d940509b21bf42b48f4b203a161c43385ab0b1a11e432b83f1009a172401481131076216c06a87930f522264039917728ce14641cc8d8103e62094410800d0f1605ec594840724e10e66225853f11a218748e2839907f2290493f8a4d080a100c1e740d5822600a42d58785108618643e68d811652100c06a84269f731dc44b186c302ae2914030891b12c64c749464687840a1a1a7d7c421032226aa7d2c4bd021d3e6e10380149f2b45bc79dd1a10149348e2e792db03ad248e5248923135602dc6914931817224c21b2c36510e531fe2bc857518fe358a411ccd1104519a63bb859b0e42181c3248bef0cd11a0643d88dd175d0f2e45883ca88831a042204eef87461ddc0cc823d01992f2632c811117911e7e0ab8f9481a7034c8ba84290f3d3b3e1e48f3a99eb17e467a429781fe014414b4e7f91de33420a1c20f02862e02282cb490a09339e3598ce69b97372c6524b0f80622c3c05e426d84da029245fc061117d39be2d8920e9743066418b8ba09cd300c41194e5f8bf618a41ad8e4725e62bfc00b8217086d391e1a895409c7f262c1ad846a9c73156c340917c9c5714844594e278406167c222861110ee001c64d8e3f086d0cbe014832e90472c4c832882296f7550421b81ff03ee08145bd8afa9bc740d470f825f1f4927ae47e89eb1c4d375e73480af1bad3736a6393ec84970c6c1254be992ae2fa45a54d55840a11143088877107a3eba6a5ce8d1b92097c76342379232108447e8e2b1c5e37dc70f8e2508f608da5fcd2211d32094445d805b09e52fa65f48fb917f1317632c8d4a944310dc7ae8c5c91c3158462085ac910701ac5f4480b86a210da140d2af0216037c14047ab81ba474a153c635054d168e6eb8f1107e23c02091d05f1c5e0fcc83d4015802a18dc03081190246087ca46833f10ee397a091c637002a1ed41fe80610246046419f8871227a01843088877067e45bc901825127da2c8208cc0ff020e04640da820f0b45048e03080150c6e0cfc3d5812310ee087c510436992ca220c5344123802a18dc3d58061071a0cfc438913d0c221c9c1fe916f02460da23d5c1cd023119be3a6866e8ce3018455088e1159918de030861110160d146e68671043e08e4030916f255e076c3d5831b0e5a1c9431b4671802a0ff41a2823925e635549478dcd00c21844405916f084247e4895831b2296)))) (q (q (ReplayFast.packedGroup 6 0x4f541f68da12776424215dc071213640dc153826b05723b540788e3326c6423c7e193cb0f9e1f6c15d863901de000480c88a121264eec222909124420fb49fa42b9a06e0a9c13582bb0c7203bc00082b901921844027826114710ae648f80c925e21842153c07121363f0c2c8903704b20a9c847800100361f443c3939d212209ac07782b91d620d448c193bb1d323bdc6d042b980e2426c7e18591206e0964153908f0002006c3e88787273a42443eb881704d603bc71980f107e622d476a846d2776424c20c909926ae29148c88366854f09ac81b93631c6603c415c426b84d638cc02b9363211e0a9c84c841f057d0a9e1358e3300ae0a9c15fcb991da90a9e7e19037000201c484d825904d638cc9b1908f00361f443c387cf0f0a02a46d093bb1c72156c84884250b564d641f68b1707a909ae038909b04d60fcc196908f21264a842d08ed523d6107484c426b9a120194135807104e2005449c426b9f8601c484d9037000236ec8488cf90fa61fb412c9415054638a416386390bf609ac038909b07e607ec847426b9f8640dc0388db5213501c61368e33054e3b5481b80011f8600c412b80710fae08bc3f78311211e167407891490782003c7a982fd210609ac65f92790c720a8c16340718622423c2ce9037054e3b541368e3301e23f0c12b8797067a424402680710fba3d4c0b582be867b018c2d98311211e0fa4a0082a71daa34249218ff30866424c20e8651176e2f3484c86b317e6122c0cc866f18b10c4681b82a71daa09b471980f11f86095c000801b0fae1e5c6d082c52122018c73742c5809a0fbca7142a7873a0b1481b80011f86095c15392a104f6423c84c928308fa14747a981cd13550a9e1628d0906ae4244a00833d22be09aca0a913f2a2e493c8a883110bfe151c1538e01230d0cf61ab909100c616cc1f49401058a40dc0008d092106460c9d28e990c6a17fc8c18ae312d50b162d9903700023f0c1bc8f5306ce0dd41368e3304ae4cdc3ea87d3100a1fb41ab909100c60fa4201826b2106460c0b593a5067a0a8c36182c50c7252fa201c26d1c660de41b3840286af0fbc1ab44039f8640dc12b89f886f30de41cec26d1c650de62cc85b31a121f748478651179a0dd41f78d3121210dd63288599197e447c5624357a4b2423a196c3f307e2423c92190908653164412f8cf907e230ca179c6b517fd0afe5c5908285734a8476a40518f6a014c00780510382173a158c1c714060c42156c35b16e90a5e3bb891884eb200464182b8846f28fc5228a53149e246c4b98962840317ec4d741fd83322ea496281de83f312745fd4185930e1aac5634183809e134a0c0cd3d280905f6027844882b723f4710413382c62802076c3bd077e15d4194405da96e3e2a027c20702fa056c3938779009e166443a8c9b0729013e297805d0302081c0be815b0e661c9c1c5813d01da23c42b08779009e3f046e98133118a262c25888c308d6023c231868101fe1fa2099c15b03021ccc02e852f1d51013e0ad820702fa1c9c09e85610ef204cc2da88c3009e12d47078e291ba104ce297805d030205f40ad87330e4e0e2c09e80ed11e2081c2b08871088a060c26384c5057e09540c280ff020a3cf42ab906502662b120c2c87103ae0d5c1574183888a081c2b08185098207e40eb818308d209546ab832d068a526458c41f9840e03fc2ab81f0830b15842678a01094e1fa407f875e830305f40ad813d0ac214bc7699363037645bc222417d82b61c9c09e85610ef214bc030864b0c0e182432889ff02fa4a847699277268e17ac0ff8e0f0982131c9118345227209c41a484db056e27aa0bec2070c12056c393864b0ef2181c39980ed11e201742b0852f1ba60d6c358818103ae07fc047817c8303056c39387790c0e192c304806106b6374c358873301da23c402e8cc71c7e05f62c284ce82b703b4478805d0ac214bc0ee81d903fe08040c3818302b6181c9508bb10ac21de439c86ff0aae0d4c1b392dd175e35720adc52f00ba07742b081d9030e060c10081ff01da23c43bc887107324a840ad87a106a60ab47548d5c82b714bc02e81dd02b64a842b081d9030e0e640c18aad10ee21c40c2914d040204f407687790b3e1c845d483950d3a130446186c1056208fc738817b20ca27944f489fb06ea28220adc445027b01742b0852f027a07640c18187030a08040ff81dd254202a4aa5843b087203b447887790e2621c443b83990406389c47d914d06a610dc5c48cf1004a0fa412a8599098a155c1b3893315d22b5c4ba8ad1043201ac2e387a71c1239cc9268e6a827b10ec21c80ed11e20174297837307161ccc438813d03fe06ec0c1815b0982217c1a9415b90e249dc2348255157a159209ec871087615840eb8ed3198e247c1a982df08d2095455e8cd1244229244998aa315ca2ba40c08ac281db01742b087790a5e17e489881d703b23b4c9cf8f51236632143938ca9087210ec21788710406081c0878199191e0c8c2d6405d80ba17e40768561027a190420980110a9904f621c88710279050e103835a827b0174217820700ba17e489880ed0ac2043c6478ca91af2105208ccc8f021d045e7298e07157503b602e852f093a1224654939f01da06dc24d84c7098215845e088b328a24c3400b843910ee045c1d183a104a1045e5e080171c3a) (q (ReplayFast.packedGroup 6 0x1ec0878ddf1c2612e41558dd28397037c3089379009e087c2d785fb0e6e14c4a4885c905c201f403d91a10996043c4a18eb5162a072a2e4c61110e21cdc06f93790b92247c06081bd129e45b490145c9814a38622d7c59f2655168e37991868a5f39dc1a044eb8b4231ea22ec47900510a862158e3883a70a842cc8f451f82074c62b8d60854314bc7b18f451f82074c2d182a10c2216b4744845d081615dc08484ea8b5b041409e42a18a5e0a847be81d31f223d147e0800118ae0fb47c183511a8e12d43088bff170a340c2538a8a8b473e4429785a31e8a00041508f7d1be609c42d6452f8b463d1400082a11efa074c62b852f014a37cc2f48f910b5b0fcc4f445a39e5a3d1412b82590b4514be62b852f04d200522aec42b1ccd14be0e9813d1d12102c0e982a1027a3a247a28fc100023df462b841b083e0edc3088449088a3e1c7c787790a561574215842f235e0d5c538413d8c221114224813d019113ae1508f7d18ae106c20f8f871f1e38e45c284eb0646356a22ec2a11efa074c30785f915b9102e3088445089204f444742a18b5a0a842ce87f50022496474483bd04da074c62b85b30bce124c37686db1f1e1124220916f0816366c297440b88ba102a2d6c2a10b3a1fd400892591d120ef40e98c57243e131c7c785e719fa16bc60b8dd319822f0429742a185424d8c6f942a19e8a0a849508e88854316842d682a11f0d16b67c880f10002490c7c18dbb1e59074e3288f2d055a074c6f942ada6c63df403083b50b5a3e0c02c9493055a4f7c74442ad8ca60ab22d6cf2d1efa09b47c886391e8a0ca601c8591000209649f79295273909962c782651b02453c9ce42ad98ae107c20d8f8f1f0e35442fc842b253e0ab20e9cf451f22000431c832919f23e0c3eb881703a6168492192a11f0e3a24150c41d23d63e3a0e9c5bd0ca6192c7c8806118ae3df41f988b508da4eeca0083511f0e10cc21c80cb083610647448f8f0a76074c0de85331ee21a1c8d3933b0541168e6f9826d1f21161e12980a48ad300ec919454b8ca2316a297c41d1f0d01c617280708a3310ac5d544e58bf213946139451003a11a45c485790e5a194c9be44f3956236c421b87552a11118e6eb911107e243fa226c0c91d750e7e4f68f9d07da32721bbcc8b1c22184c75385f91d324884578435b8b3249a42f38d4f182d07669ef8beb00a601540de418b831618249a3865106b6192c1cd8607040e2ec413887f50026004400783c103b21ddc5ac8377047a2d1c1a24377840e1ddc03092f3151a1f949d284210e0607741b389ab148a293448d850d016e168a1adc18b0c124d1c32882710fea003c392852b040e1ddc030864b08860afc546418b88c61cdc0c586070c121134298852b0e4a1cc432584970eee27fc89c84d115b60d6c0ce8d0d1a5e30c4183897c8317192c23185310a561c9439b873103b21824303877700c227fc2218497057e0ddc1cf818b0c0a397a1bbd29109be13cc28c89ab0a5e0ddc4be452f9d763bcc7658e7d05ea2eba28cc001138a3aea279c42100c221e226fc2071741136635884d088c7192c103846303b21824303839b1c9a181c10386510eee2ec413487e10b7616f411e87270e0a4a442558b7712ae23944c08bae88c7076430486070ca2113432584630eaa033439387210e0a3bbc94884ab073616f4784896b175e526452244638c961ddc328806104e21f84103910105c6137a226c6b10d222322201c1dd1f5d0766103864b00c2032429886090c0e1ddc201858903b216ec6e941d9889a01843bb80c90a62100c95080950406182430381d9117a061c48f922308c60cd43908c4e88c714c40ec88bd009e16143d08bdf095e13cc221444da542018404a80c90a62331c3bb81c7089a1a44918895e889b018406481f70c0e18243bb92a1012a013c268835b0e420dac6348437088510d638589aa884f07fc0fb81d688074a8404a84de85ab0b548c141b3893a4b54043804f1879025e0ae8fba812b081c2038097012a005c24e849b0366100c2b085ad040e0c644a444038366101c020923308061344064820703824b5c4a441b397aa03241038407008248cc5dd849d092e07044a48d550ca205ec1388b030365101e02080c68807130c26382071566112422082050c52202a150c403080e01ac1508a7a880f24dc49444038f8625921eac6e70d350e763a687550eba07f21c1c04f0a950df62cf866914550de6241914686eb0e0c569871324120df455f4365802a0d2a0a3c48907fa051a170c01504e106ce27889f8823f047c170818f03650d5e3e58364867b17e40fd431f84262592011c11f063e3394011400d95a2293c0068a4a865b063c8fc431795820272125c7550e9a1f8412543118e9a0c5c5ac42098cae0822163c731092a05e47088c8b0bea0ba4161c59f05762ea215fc3a30c0e18243258eef16820d4432992211f3e391c64b823d03261b741c591010e6e19944d842bb8bee310a15cc64f0b32123443a92370bd90a9e0b18e9884d7122490242358b2a00ac17f825b046900a6014830904be4932038c2bb00e2426c81b82a704d60ae476a80f11c664d8c8478fc31d62420c9e587d10f0e18e40778259057e0b0c84893951b410b0e1f6935905861b0c11c8ba4857f01c484d9037054e09ac15c8ed501e238cc9b1908f0c72) (ReplayFast.packedGroup 6 0x15a47b442a1858a379c9b18f651e6e0a847b6841f083239f47b485f90a3219ac7b38f6f07da255a150cf1f05420cf6162826d1bcd0a861628de71ede0a8431c8c1717a64ec4163cf3704b20b146f393631eca000456f855d29fa3d9c0e983ed0d490a867b782c51bce4d8c7b28f3706523d9c16382a115bd0b1e1628de703b3081c0ec42c5858a4a8473e85a1077a12642498f6d083a3da459d833d09d6194c39c42c59e6e0b1412b8f1e858b3d9479b80011e3e006c3eb8797058e39f456f80f1083e0b147b682a11ecd0b1e79b80011e3e006c3e78785058e3db420c8f690bf22eac28c8d05084a3d9c6c08f6e858f081c0328f3700020b1c355813d0ca23dbc1f98a5c8d57081c7e0806109b221dc30882e10e4a343a352c2071eca4a0c56f846d08ea13947b5450395da2b1208fc207023d0e4e5be83931d5a140c35246a98672504a350c6e31eee26aa343c62b26fd1a0645f84488cff12bc150855b0c36221c5ff8db68cdf1f544448208821f043ca1189528c8f130c1a24145982a051231bc55b1145186e2ad8495099638e421882a10ab6125425784b507be186c96c863717521c8c299859f09f918de24a875b0e6236da30dc72b1b7918662cf86251751180e183871513810e961d2804d07de21ba2ffc0f1017917b665791f48bd335141508d3e8a0b120428245e7946a288a2f2c5e5034a068c77845e598c243722e4c113134116be32c91c88b2706940d08f128a0b164c08886591a49140e4ca90d289b301dc52d44bd8fe252da22fc06114ea259c53b873d147510d621a845f268e378222fc43504a6117c7a18f1904b6489c3798f34886b167478c84351e85117e78c843584a6097c0528de083b304140ec4051820a0142211d35b0012275a1bcc6c306f1014602892da81fb081c07e441180ee35d2028c20700a10ec62c7939c8747081c55941cb8e96072a188c75d06210e860828ef686ab1d743434353876a141219ac0e51e2d0cce718893c85db028c20841e98eb607a216bd1bb00ef018403b4249849e15fc2ba8c6b0491020e2cc8082855f1d8430d42ab8002108a14dc5f51e0502ae27f80aa8513264c29642859c7a09c2121c3330d6d084e2c189d283c30dcc17641cb8eae180a0ccc59f066905360008c22828f1c14298838b101d04861038198823f0274142410f842608544804015802a0d0203bc6110242088c08780df074601dc2d780ef0bf61de443b949110e2316408f80a50876042c3d5855b1ade455c48f8d2b0ece1c1432383530e7211a41aa8e5d158e06a40f0411f8242043c2d783a30bf65244170807b00fa21dc06f887118b21de4111807705563ac411c94a30ab635bc0a386ad1ba6140c47084b9097a227408f8e5d055d051e1d187a1180a2c045ff814c82430484087814700023f0430883a30bf652440e58289002e090c9f687051b8e09f2144c6110242072c2fd9491051245bc0a3800103f609f42fd949110ee043c7e08001074601dc40a8d7b170a374c90191f524ce10d438b8e6d160509f60bd89e68243184408782ab02124d8c08780a500f601f406f83a300ee16bc14d8dab1a36110464b83b11c96301413e85e50a4a129c09086a08537029408780df1d6208e4084810504da051c00083a300ee16bc5c28bff1ba626ac4b58c050265051e3088147014a3ac40878239055604249b1828901be0e8c03b85af180a21c4220887305361cdc5c28d1b1eb90a6e052826d0746237c89c877517fe1acc4518f9f062e117c25341478c22051c0e5c1cb021d08061c89044828f043c33f85fb03f6184414482ab22de037c1d180770b5e17bc99581470402550468d88488403491c9ca91f52a1a419463f8200828f0e8c39b838d1ba60d546d58d1b076241940a38e2c8513184408780770b5e041c08287ab10ee0e8c08285fb1a0a0b8448f8705020e037c155824f045a13441a5884e84232b8c8c3420182f6282a0e5c3a30b5e17ec00a82710b3227ca0d3d04f1d76107c824410f821e18420a6cad1227204cc4a889b5137e05344dc410f821e4caa09fd1270b12090416e410f821e17ec142930304d2168409f810f0bf60a140e585af003a4bd403b81a70c0a33541528baf0ac9069e2d085790bf60a14050860524ce4a44382801d002e4de439788ef19aa313c8c18a0109a104fe08785fb050a09b40e586050b5e4a44382801726f24bd43ba932b0b4225bc09f8dae821f043c2fd8285002e21dc1284133834e327c77081a11ebd043e0e585fb050a02843029267003a2bfc9bc80770b5e0ff416b820105e60844111810f03f621c409942118b5e072c2fd828500ee0ff410082d704224de417042118d8a25dc33842018b5e4a4438293790bf60054362834b040232dc10882231cfe2a820e5c1cb0e6e0e8414481090bf64a447918aff13c10a262fd8285002e16bc682887705c20932140cadb09b1072e2fd8285003a1cdc6b48f2280ef17ec10f861103964bd41448285252201dc1c591f7092e35e20e5c61126f2013c0e582810e4a14c41558b85045a1afa140c1cb01be18449bc804f043e16bc2fd829b0e4e1ab41c5810f123e058c268822d050209b4052833f10b9072e30893790396172414d87270e5e0e2c9f6801717850a6e308821f0bf60a6c98245c98b92087c14dc29b123d172606f9379043e17eca4693051e76))) (q (ReplayFast.packedGroup 6 0xa341d0865105ae33245ca8c5f19c201046148481061230ba059c0010a7e02cc5338771067902ce00092f5123e01dc2a285410192194c05984391756102454040b3830e3f0400085450a82150c29f8a8315222a54075870f234e2f1c35982ae803715142a0853f058e2f2c0598c19254235c4671800104ae18e43288dbf07e609946c785190036247c19e8a7514e61026387927484af02cc60c83a7003732ec64980b31832338c00092a11ae20b1c5e5859704ae170c00d8d8f0f9e146440d94f91b390e9e03b813c8167324c2048d9d058e2f2c113848b19764e546c787891ae20e9c05680b31b7634446df4789881236742458cbb272a363c1638bcb0b2e2002245c08b044e10246ce82c717960e9c6b88597277620fa1d3c4091b3a0b1c5e58027229649dc92181d308da363c1d3804d0f82539c08987888813150420d8d712296168493b81d308da324c20e8db9091636b4a7380fb108e353441793450fc50b1e424826d1b7e0b1c6ce93631ae2324c01c83a1197653e467184091065212660c82c71b3a4d8c20d8d70858f4eec64982c704da36fa163cd8f26c635c41f69393103e1e14417881115fa0b1c6ce841b29f230641d08cba858f4d8c6b888491b72107c1638051183121269b18d7108da15042a1853f1c72156c272842d16ba2d7c6d6833508ee134c0e9803d19cd20fe6c788018b86338a3f1d4f919750f5e2a28543009a0fbc1eb47c1890a36b22e1c001007215142a18257009a0fbc11985c307ad052e4ab814b175d1e8e6ab88008dc3077485c92111f750cc652e891d13ce29ac52a833114cd188e03580f90f4605ba2a7c2630c460cda214c2d918020b6a0c9cc6d032623a2207c157085105d6035821910d621b43db861502ea07b407c436f9f820a7a0eac21f234204140ea415d82ba4e2a14fc07724dd09ce0908703081d06c63a987608217153401e8041021506b655481938a9e298459b818500c22cd44c3800103262ccc10d836f1631064e0c980610ee1064e000818501be2b1c4c389cb010e1c741c081c9072e0e340d68193166214340d887c10fc60a7c13989dd04f63d020c9c2230a42064c2679329096610fa0d6c9871396018459a8b370ede06b4599454f958e29842a789cb010e1c741c081c9072e0e3438286e100c22cd459987730e0a261c41f822d16ca2bda41fc061166a185c5a146e18eea000421d84c5164e2c6459786e11d9d153e030854f16661dc602786108a9f153c51b8077244111c62b0877084233bec1088f3f08e2074a41dcfc122a235d2410c9ff16b11a16342858d0b2a400c74f8f2b18423ffa40bcffd03463c9a10ac9ab042a2472108cefb08e611fc83a4207840e084200ac207002918661038618873b081c1ce44e5840e13923f3c2070fcd2056103889c862f081c18b4023840e008a170c20705c10d96103836486fb081c1be435b840e0d6a158c2070561203e1038fa4813b081c04e41fd840e07f2334c2070cd10ae610382b8879f081c1e74805840e3852401c20716e90d5e10383569003081c5bd47f1840e2a323f7c20714ad1b2e10386ca8fd7081c6814359840e0d6238dc2070e351fa610388ae8fbb081c50247cd840e268a3e5c207112d19b6103866c8f87081c69c41d5840e07523dfc20718c51ed61038d848513081c14447b1840e27f23c0c2070f011e9e103895e837b081c0de41cb840e072a357c2070d5d14b6103852c8aaf081c2ab479b840e366a0dfc207037d1836103860c8f2f081c6f4440f840e103a3c9c20719d109be103826e8da3081c36840cb840e032a36cc2070db11a7e103869e8107081c0414771840e223238fc2070e3d085e10382168ecf081c68a4765840e2bea3b0c20717850f6610383d88ebf081c5f7475b840e342a3a9c20718811d361038c368e97081c63c408f840e023a001c207000516d610385b48e7b081c5da472b840e2ea2391c207171d1c2e1038b888dfb081c5c246f3840e2e02376c2070f7d1b8e103898a8cbf081c32f46e1840e230a36ec20711751b5610388748d8b081c40146c1840e1f2a35fc2070f61173e10385ce8a8f081c2a3450b840e142a250c20709411236103848c872b081c1ca42cd840e0b32107c207041d19ae030866a8d6f081c6f546ad840e2e8a08cc207023109f60bd86ad00c2080c0bd86b7160605ec81c87eb04f91ade0bd87770c12181c581903904fa177404c891f25ea517438287c68d5b1ab403b84d9207217744f346ad9232242a163c47d058d190e17f81d28c3b08149f34509945e171c51844298c3a4994214883f1116214c284864281f3086407c4007840e001a2e8d1dd0ba119161038ae281fb03f4052436f8c8a171c1b742c3840e0b0c2a846ab868a1a961038dae8d1f013c221467f8ab63ba2335c2bf088517be2e381808afb081c7179293061227f46f043bd885615f21aac207050230da19ec0770191079610385990dc21b542ef8b970d1e0792163c47b03a50b16261867e854317e421d94a7175617ba0e4c2c51bce4d8c7b281c905423db420f84191cfa3da4082939f17ca545422442a183920b146f3887110ee0cf47b785ad058e3c7a0e4c2071e6e0a847e086070eee18241628de726c63d9403083bd1eda30dc0e48adf050210e471541c9840e00ec0e480c90ad20d54275c04f08810ef620f84191cfa) (q (ReplayFast.packedGroup 6 0xdc010801b17a20c1c23d8c0d0566008400d8127006e2f44183847b181a156c23a8c07023a14fc60992ed16fe0fcc1468a74860f14fc20c8c0d0ab6125c544828d80022f82132c6530e5a184212bc64b1935049e01b83b904ae008400d8c031ab231140938d77083e3654019855b1c72125c21983951b3209941f98bb300b24b6c084810a84cb150c29f91e529ea2d72093c2570042300c1dc8d59006e311420f8d950a7e156c24b828d1a7e0e546cc83ed14ea02e414a894700ee32b201bc3b904ae008400d83c1006e00bc0938d59090209946bb830706f3107c6ca430789fe04a42ad83070bd206841bc800119a50de62a0853f152a2a2472a89aa860f38e4219855b0a7e463439b80611916334c50f8001037e2492093c01b0042095c1dc80370a8614fc20d812708da11e423f8d5f1aca156c183918d0e6e192c329873b1992048400084b115210c1e00d83b90042095c01b841b1a6a0c1c093847f1aca156c29f83d11991049e1e080370836049c3ea94f2824f00dc1e0841b011a04a42a285410a7e22243c590951abe10746b28127106653e41ed8ca30ae20de469a8c4b1e9233242ad83d18002293a1bcc58d060e0de434141278fb2106ca79403787822fdc60180370faa2f84000889317ad00de240803704ca2ff42a085430a7e1e2c84a8c07024e192c3298be10002102420c8c0d09ce04842da84bb09160f8a093c5410f16425460387f70f5a2224240803704ca2ff44388419181a46345f883070a0a2f9c0938483095e47fa1e0c3c1072a304a1e0c3d1078236641cac6510b32341443b8c9b0bee0e521e8c48108fe35ac6b282b38b321944159835a8783106c0468d6b0ca216642a285411a42341464d87130be217dc3fc83db0d86151c4188d1311120c042c043b9803600841e882570782104ca3c845b191a19441dc8d0488b70c2422d8ca51126094c000854b19c1116e2d085450a821f3c40d845b0ca233846cc8521011a17c41ed445b8faa22243e7881b24ee11b42d081fb0c224cac38985810d861fe46cc94f91971104e60986511a0a47a4690854b17ae1fe4236871304a60c243618dca87830f048a58bd0878316842a285410782314c6228c1f0ca234142a5808d0b2a4cac2f88253184a0f6c1498edd10650f462d082570042452c1e88c4517a210748f58c4c87a3006c010825724ee4d84008800f0b424d1ca3c921f0826116c1e88c7d083a321a22dcbb3083a2efa1e8c54129e21f3c421909507a215043e78843212a10742428da2882715146018bd716fe53c43e7878510363604a7c8bfd17ba17ec99582870c261c1410b42578bf2008400d8d0504ae104c2d08d5117c2338462f8cc9199e00c41f6826523ca11b423d8cd709ca336a209c5f91a0a183c3098be119c21c4c2098b9508b633248a59277090a30a462f846d0052335a22dc02700c217e46828ce10a82150c29f83f3111e47940278cd716be2d7422d84610679104e03086530c9617e42a1853f26c645e46648bc1254a2f6c3818439199e050c1f68b5c84af00042a285410a7e095c5408a95248e4c34204843b1075095e2fc85211aa23f0400085430826184438182570abe156c0908573085e298c21d8fc1066a1c0c2af81210ab612c427a883a8ae715142a18a7f09620fd2209c5f90a42000400d85430a7e18242098a91153a15a454484c3153619d452745698cf6293a209c0610bf214842d080010a8a150c21c855b0ac224845378a7f131e104c320843f098245e44b484b3110629f2290cfc1000215142a1853f0c1e184c32984090e06050c53f848b88722a42204c5450a8214fc540843915290f462428d92877317dc32287f8874f0fb41f98d8307a22efa1d0c143070713a438384e70b7a1e8a19ec64b0ca60a22163c4af07790a3639b8c4503a24dca132c3ed11c6041e8c79392813302645c682671919026612e825b1789008613280990a7e0a340108bab235e0b1c9108106858f008413291af17560a34950853f0a32041421d82e1172a41946708c5f04be2872083c001020a10ec1708a3d1531008614682650c224a840108cc900020cf41c18d330da630e2010c28d01fe041c00d82650c22151429f802119a600041c182c714fa10ec54443838a8a150c1c1843b098229fa1c1c5410a8614fc5489507152900861468105003602641328611254214fc010838313ee11b464c94f910621e2ca77841919ae120c66d438390ee15142a1843b0a5613042638a7f169e52fc00084191d01008607f8107020a184443b85450a820b1c1c192ff1a66008421d8d6f16ce2d3453e8521083220aa010c5450a8214fc5aa88f913be266c54483b900022e5464c8c2900ce024c2f9812b00410e0e2a0853f009e23c45b942c790e21844085848108ea0b1c6148c490e5a3f043368796867b150429f8382858f11ec2408c4c851b04f4132c09900c2099464c80c904060a34027843927be322c9508bab172a0f9c6648cd3199e53e441683d6855f0fb49c9428d8a8214fc59f826501320184064801b051a331432992310ae60dd2146c06101920734614935719b6194467092a11992317c23f8309185e2e542b4841919a5099629f800114ce000421c8bab00c2006c2a285410a8603245408a7f11e213042628a8714fa19cc5424257800214fc533409980360e9c05980770132) (ReplayFast.packedGroup 6 0x1e6404c85c118a601049a8407380a2006c24386610b7e163c2d582af0f0a21fc039869d0d861bac2ea809918ce4f6c5cf4073855e1e1443f85ab00a2006c2438661078e000c01d81050b0e0ec48f786390d8611242229381009e18b418780c480a3167c00d400580060014021889b00350016002801b00e630e424e805080e701cc00280030a8a539c422881d013e049c6b581051b022e9a093c09f000615146b58d8112562e9a039c00508da01440398473052a3592028c0050006049c07b8845103a05240288ba68293006c2a28543009a4d741ee8d6b0b4a33ca093c12919de046c083c003029201ce001801b078a30e2002c00508de11dc236807301ee211440e812680e71d1c0f381ef0e7e041c01683ef07ae013441287850f321f6443f81d903f2307c12f8cf907620b0403941f980060104a7692c71a01076600181d929da006c6d98d010b364bba0ecc01b18a6337c626410783b2000c0838003020a30540fc41d980062e1ca768bbe820f07646264005800a20443c2884329ce049a002c01b0a82150c08394e708a61144002810d0ace19541dd83ed07de0a345c38a0717890a360fc809f18a507e60fc801a820f211440e8107024f0abc00d812717da000c0288c52824f0f5c04f8bc507da0462083c845103a0f5c0838127013e2f12093c107109a1f640018105013e53146468d2d014a165c1298748813f33ec00d4003851a156c04f837d083e000c093837d189a0b1c1bc8d83020e09b46d94379851a157c1bc801b08560164a4b880724ba27d43b3865f09822db43818696858f2efc6438127189a0df42cb82c7074e349c12d8748858f049c626800306f20df43e7878510860f5ca738d83058e368a1d3c01b0dd60e9c6d9859b29850e9e0938c4d013e006c67c81fd0526351462a8cb280070df41e8847d08ee368c0018d83074e36cc1f69393104a1f6404f8c872796336a1d3c37d07a211f423b8da3074e006a1e8c12706fa027c20f8c4c8007000c1bc43a78cc211b4aa4437986f2156c146c3a7051a006c3988464874f0a341be809f0a7e0f4403083f507ca0e9c4ed43f5813e01841be853f128e0e9e20f8379074e19446d943e5816e027a1e8c01b19ea0de21e0c723097d0a3629f8127051a006c0ee873307821cf42cf854318de1a642618b38878311241dccf951bbd0a3600d873107fe006c2cf844106fa149c1e08f7b0ca61cf4314828d0741049e1e8844107720f44093837900360df43988dbd0a760f941e0859f18ca13f41ef84f287cb049c00d83e509460de21f2c5410a7e0f445b9837d076e2d7a1bcc37d013e106c1bc43d1824e0df404f841b083e156c6ca43c3809e021a093c01b093a006c2fc81350b3e049c3309205092213b40a186251935049e00d85f9024e04d62cf87290ca6182a093c37d0036049c1e8842d026a0f042fc859f07861c840a143c18a8614fc1e08b5c8787006c2fc859f07850f462fc859f07ea0f0e34f860a826b17e400d859f08724ba43bc872103be0482093c55b0036128c71c842d06fa17e409a83b7024d0f062a1853f076e2dc21dcc49d00350df600d883906f90e0e00080270bfd0df6664801b0b3e0a546b2809f083a35642fc852085db11cca7342958036167c398829517a6511ca0e828d8bee0a3214ac01b0e7a1cc42cf86e8851b1cc424a872b09f507f614e83031ad904669c981251789027e00d809f17a204642528bf681ef196c08a80f6824f006c2a0853f16be512c274872a8233006c04f8bd1093a046434f8ad88233046400d859f013e2f4424e87310e421ca4606841908de300c60385f905ce04740a1833d1935046600d859f013e2f4424e85450a7e049c1738661096207f439887210e52303409084190c5a300c3208b6905da158408c41fd813e2f4400d82e7095e2ff424e853f07aa4e0460984c507da2d52093c01b0b3e027c5e8849d024e300c2fc8135051a1c8439483f5085a07f2146c01b0b3e027c5e8849d0d3e4df209ac01b0b3e15142a1853f1ef6156c398864b0ca614cc5b483a116e1049e00d859f013e2f4424e85450a8614fc1fc8419181a3dec2ad87311b6e192c329853316d20e0c5b8409f97c2027c60185f90036167c290409f813e006c09384951819049e093841917ed049e04f84990035027e00d809f18260f54373837c813f049c606809f17fa028c5fb847d020d028e41c801a813f049c606801b013e11cc23e8c0717ee198425791a91135027e04f8b7f024e303400d80a310722fda051c3f30269027e0938c0d00360f0c5fb847d00360f0c5fb85450a7e10646018bdb0856027c051847116d104d62a28b4d083210ac60141278036049c24f8bf6824f049c23b8c0718ca006a093c01b024e2fdc1328bfd0e620f54609810787da041c09a42658c36006a093c49f003504962a2854329c900de8c788e2804300046644003895e10ac1f28aeb024a1584001401b80420ee401b8127051a2fdc61c83c104ca0a54325801b0567125c37187bf091e12c42738120852b0ee4146812700422fdc01b8c390782156c2a0853f231a0acc2248d35152a01dc14a8ca280370ee4146801b024e00845fb803718720f042ad84970a7e01846648001081224945448ca90ad22a721e0c41d1ac90c1e6b583f1174d0a36093841b05190ace132918d0c2248c4922428d824e))))) (q (q (q (ReplayFast.packedGroup 6 0x14c406080bf01fe05740de4065843e013c03280a70a624b2c4c640a780ca087c0538df922de037406d81d71dae4f22053d36300cb087c027898d016a01940e88531014a04040ea4065843e019489681db1e7637e2032c0a7016a04a410f804f036e13ac3f3898d029e0194000806113ee172c49a877314d1029e0538df9009e2d5a053c0b5043e013c13680a500f6040458881b7087e053c05380c50882159403b872f0e4e1ccc2169221024225bc70b40c5825201841938368814f02d410f80a500f62c440db81010d7e18c421f804f088201dc3978727014e10b425583cb1c2d02d61dc821f009e2634052807d00f61cdc29e40a38db6142a04dc00115a902667068dfc812f18ac35c948a8103167c300407591da23d45928939198602d443481eb035d009601286eb00ea0294012875b0ca2192c2cf80610406184c2fb809680eb194401280610dd65042012d2a100c2080c328864b0ef624ac03a80c70082026c012855b098a158421c84c70d6e27d412a8b4b20ca2c62012c09b0102018403a80c700820094325865104064a8449580990d4a03240cb8cc70882031444a83eb014603dc4ab83b7169503de0d4889517b2378c562865920ca2ae489f848106164722062cb0313f233440f48274813702040308075018e0104325865104064a8449580990136110421980eb00c20adc8328a0b0a5e2b1204dc08100c201d406380410c96194410192a1125602643528cc701921dec2ad84c5098e22f429681e904aa283c0d48ac68103018403a80c70082192c3288203254224ac04c8cc70ef60cfc5ac809b01023a64062855b098a131c29682551632210456340c581023a6422080eb0fca13ba04fd0651589026e030892b25421944325820301320cfc03a80c700821a9466380c90ef6026c21c80a30996027c0de93c30639027e3bd864b00c203243288203198e4a8449580990d4a0cfc04d843900ea031c02080a30996094c36f809f03ea03141e08436818b018403a80c700821dec663864b0ca2080c950892b01320cfc5ac80c90dbe094c352809b0872028c04f81c706ce2aba051c36b0986202a04fc061198e192c5ac892b0192065c32884cb0cda095404f84b710460004538409f887e12fc0b98e98813717dc71c8bab088213142b0804f098e05943c686b71c8a184a03ac0610c961944950892b0192065c3bd8be30076026c1298075050a052c18788231c7252da04dc0610c962f8c10180c9049a5054645830f0d1d026644380978ef609c43c940758d82331c03a833f16b101d637a86b505b900ee04a8c908043045c58c401b86ae0d9a004c1bb0561001653d892900d625b2001c09f000a000c00d800900424cd46a94021800a002463b8d890076000c1f98075187e0104a768d832546008203ac075000a002463b8d890076006c0628d7d090e025c6c1847d185e0c0c61e87331a75025e00d84870cc201d437582e880eb00140048d890076000c00d80751b061254a76810c80eb00140048d191b1200ec1f98c7700ea30fc23e856c80eb0014004801b00ea121c00182e7016610646bb809b080d01d600280091b1200ec1f98c77004335f4237809680130264132811d014609946a38099004200ec0328003277600246d180c5189a010416b82711811002612f83f3005a15142a0854301ee11bc45a8c2f10222064409881b10861e643c3845308a2002c00485710ad601d41ed91ef0672347207bc4191b25028e1328d47013200ec001801b0a8a15042a18c8d1902321c1f980c508de307c020849d169a2d445a983e108562c2a04cc0a304ca359404c8d471abd02660518d6b007631c412f85910042344c04c8c39020e046c67782e501ee32ac2e241078036028c61c849d020d026617e816b022611cc9ad40218076006c04c86eb014635ac63882650366359461c81191abe0bb442687d9004102661328099023b36cc00184190a32366204cc01b03660994375803b023204740628c4d08de026208ec03b07e631246408da308fa17f466b41198036121c25784ce8077046401d8005175a09945df8003083214645d94119800a000c00d8119269e2e446a941198006006c99a8ba6821b30fc0628c651af9031623b94e9116900860108cf8816704740209253036a0704556918502c210fa04cc01b0a82150c45a88111086114c07b810d185a0c4c89940978b1e00b41dd88130f0e20643ec881110861d1c2a081e703de1cfc2a1825f0bfa33e466b845308a200242b58ccd0582174a028c59b04ae21dc30684a1297d001604f8005007601441f683ef178901460518306807701cc00140058146001400180511abe335c01d8d930166027c6588da729f220b4157403b800601440028c810146357c66b85970b862ee4082917900760f1c00d85430b3e17e404b8b1a80a3028c0288099174e049440f882f0146006c3308003199202cc65194f91ab24e7c2fc94fd09da04d43f0409980a2028c001810522f200ec00d84870cc2031404c856127be305458e85ce81330264001803b020a45e4062801b090e15042a1853f16aa2d8c5ae844116be146c25984611aca37940de4099800600ec0829179018a006c24385410a8614fc0278b5d16be1124230833d11e10146001805100e70414495405180e6014400d84870cc2000c34e86eb0dce34b408c8bc5104a) (ReplayFast.packedGroup 6 0xee4bd81e105d63c62006c065009e112401d800d087a0154298818280ab015401d800d016a025c3bb865104e2015c06389910fc9031e06681dc816b01940be803b001a0194328808385c609c202ac05500ca013c34340558076025c006843d009e062c11e80cb099900ee04180b50716015401d872f0e4e031c351875d09be03746688ad1064e2b141c28ace81bb020c02a800d00ca036ea138d74818f02d403280c70fbd020e05a80550c12181c04186bd068902d605a803b03ba01948f980b50076077439687250a62015402786090c0e036a05ac065027a015401d800d009e1ddc3048607031602d4066872701b7192c0a184c8819b00340c5928900ca331c3bb87a1107a48c49cf92dd033a1fac5a58b0c816b019410186070c121ddc02785290e4a46c4325814313fe110c72389bc80ab1dd401d804f00aa3f0404b86090c0e009435883550fbe077202ac065009e112402a86df007600940ee80838c961f7a02ac6df00ca013c199803b0e6e1bf413a86170c9636a201dc00d00ca013c041803b038606dc3978727087e015405a8d290ff502d619f87650cd6112202ac05525b500ee0068083007601940278345063209043da883d0516112201dc00d00ca020c027833f016a00ec3048448816b1e843598531038a06e467f86f280771dd4918804f03e6183c01d818b0cd633fc26593a504a21d8c2bf86fd0dc1020e0328205001a013c1d180970eee1a0422182bf01d20e6c3f887e50e4a44b2006c0b5001a0334052808300ca013c22180e501d64bcc1a588fd25561dd46fb86810afa290a066c065009e0adc0758442801b020c27c80b5001a019406680db12320adc7e082970c12181c8e880eb01ce4f2432087510e4a1ab206dc08300ca041a066c0b5040a003403283a2816b003403280f700ca02d406d8919056e3f0414b86090c0e3aac74780cc81b702d4041800d00ca0d041a586b50216036c3ef80dc82170d0405287b514860c5447e929281bb0d2c36180a50e2632dc37f87051a0e23f47178df72526387c6e4803118b9036e06d883c816b020c27c8065016a03740418107814a056a06ec91924460ada05ac083001a01942fd80b50e0a4bc41c5811b01ba24647e082970c12208206ec4f1148502d6041800d27da47d400e8e0309f235e429887508107003404180dd0716070c0db872f0e4e1f7c05a843f0972041c9f68323062d041e8a886ae816b03741c58083001a1cbc3d881cd016a081489b854f09b503760068065020e037410283a3084217ec1548afe820f06d40c38b8281bb003403280dd01ef01040e080950a99037605a800d01060ad406e81c50f42098c19b8bff21de08b206ec04f03b6083c21f93a30e4a1cb437e84b919fe0f2c2664083801a0194041883d0d1607142108b1528b9020e2fa87570e9e1d7405a800d071607340e181d101ba083c70180f709b60cdc5ff86d5010503de00091f50ac9037600681b703861d5c3a7875d040a16a435740db801a06dc0e1843f06320d0205ac0b500ca031e0278680816b00341a0834b0d6a1dd411687df0e0a1ec404b828b004a0914799409780ca05f2006c097001a1cbc39386d528c6025c00687270c0e0ae204bc00d0e5e031c06d80b50616025c000800d0716065c06280dd1b16026c4ee8737014a44646f8847f0b5e0d241898de281bb02d406e831b02f503763ef800c81b700340e381bb018e036c3a9875d0eae51c452c817a81b7013c032800d071602d40e381bb0e4e247c3ee82610d5d031e04b8001016a27e4062ccd1062625da05ac00d016a1d5c06281c7037606c2062c00d0e6e02d43ab809700020e2c3898197018a15243b08d8b2232006404d8f9d13ba0b642c6847f19a22f2429140c580023ec476282931b16404a05ac00d07161c9c3ef80b50ffd025e006838b00ca025c48c82b71f820a5c39387dd0fbe02d649685bb1b99025e5218cd1148600341c588c5012e11b44638977062610a204bc00d07162314521806514c2279c2c288fd086a02944e8400d812e13e400680c5014a019448c8fc1052e4a843038609004a080c1a580b504f9003604b8065009e0774392872d018a246415b8fc10c0e182473181431d560a940064097812e0c9c19b82630eea1ad417986e5018e0774392848d2921031e19b832704c60bcc3ba86e5004a5242060c0010d25025e063800104ea025c06092890f222b1a060c09709fe1e8441e80c7014a0004389819701820d2c7d390471e6a40e426e85dd2082247c2428705033a081c13e40c18f4220f40328cc70eea009491881f303f61e9a04bc0c70002025c2989043209e0d2c7a38147123d025e0328cc704ea4a2406088b90a521cb49fc84690e1621c404b80250695030694480c0818f000413a81dd0842390429887250e5a17ec37780c7077e1684007801126564bcc31587c6818f000458284e309022b1a062c2751485030613a8eea816b43bc35640a79c92175ca57406580ca03fc082821f00c2013c03b887710e24aac2ab80a70882488406080b514b6334433840c181fe02fc060821f036a030a053c065018a029c02786910d2a496c030826f057a018467a8105068a44e403b8af3072a09c452d40c5814e019407f8105043e0184027810b14ca4a244388557018a09bc6c68cb4818b01dc0f88a5b016b0e5417040a780ca)) (q (ReplayFast.packedGroup 6 0x26aa0a7cf0f1d3637547868e8329e21f5444487d70f5e1f3c40d825f061216342368eed0e2a06943428bf50a6e15c432a8ed100160f6c26a81a51376180c16f92cf1df903c68a59363223203b4048841d02a6490c7c281a324ee11b49b1914b012220e49218e611fea3e148858c9520d2053c2c8800101e214dc0058b0e82a7490c884414f84a6097c13390011e4e205c7e5913f237a0c2c7df82f50b5d03b60a791e8812312bc24280ec8093012404885d882a317ac220414f8b3a16c48a48ced001e130c9aa414b87261012038c2ff00e105260038610828f166413841258da6072208cc2590b221742073c0e7072a3cd407bc27100d1039e1368f6101ce018431c8f3526c63d5c78e83291eb24eec7ad841b125639ea073d3631eae21dc30885ad000e39ec20d841f1eb63d7c2ae87371eb23d541f6850281971ca409040ad810e074a034c4d9123219440348919056e3f040568245051502b605680690686000437d89191f820adc4ab80e701960d44905824f1556233a073c2971f82181c0668001000e26ac89f87e10e4e1c143928c9702662dbc8a58750815b01a448c82b71f8204645a38e8f031901a60568b4b123201a400080a511fa039c24c849b024a03dc52141258ef604941a040e780d202b45a58957056e130c1a880a5098e24643bd8fc1000211047258c97066a1c3c07388b10d4a31cc46740ad80d2000453689e7123a02b4533876d043a144c2aa886b0f6e255c0a38a5510aa25920a3c001123a08747e089190ef622c437b85130002035c33d8a42815b000448e8a6d08da2464034802524ee255c28d83b7014a156c4c24069800225940008a6b015a29b4339891d13ce0cec03480a5028e299c0c085cd12ad051e0a1867308da49dc4ab83b70a361734a1e83d51cad02b65a5800111fe02b44d5821514da259400089e7123a01a4535876912ae17348b48a630982299c2d38a42815b00044f3800111fa255c0cb88ff16963e5c2e681430ed2235c46a891d12ca4e9c53184c114ce4a2c6a081810f4a05440a98675005e02b460e4143800229b209fc61100c2223c2264127860a0bba019c033005a00e46e240f781ee02d43ca40f79bf62e6c6ee405781ee015c093865100c20c9c98e800127e202e41388083125633ac09ad45515a103de02b8127000e1a6c07b92e680af015c19386510ef615e42c1873d1211015e02b80071915015e03083270ca2192c09a812705861acc35a86d704e230549b1952b00ae0b746ad88dd098e156c8ff8ae680af0c9c32880610c960b0c35a870906661b5c3598755026a1dec0938007182a4d8ca95917900ae0b746d58d5b088223749108e4b1592149c27a844b0c9a154ca4f886b0002214c4148a3e826b0c9c328812700c2020a093c327066e1dec328800704c61ad437289050aa104963728b5a823b215c50c411b843e4aa455681dd02823de2069c157043201ac0694119a3721912086c6b10df90286317863310ba3b042cf8c46808317ec141870525e6005c02092f3021a028403b8ca6821b17ec68240a18bf604340fd92f50142104439b86050ac90436050872f0bf64bcc1418705002e192c3f840a1821a17ec979801d01420a0c382801706da04fc979801d0af2358a086d2f30bf60a0c382801706820d2ca38822c82170184083c74f0eba07cca4840e78bc2176c3bd86450db6130c38687071f3e1f2c93c805b048e039c21b40cd80c2033207bc18b1c21014e029843681cf0484383879a819b001c0644035806a033206ecb5906b21bb2066cca50fae1ebc3e788430612493484a850f22ed031e83880f11e15030625f84330c3902d617e864280cb3b34080810912fe155a02ac561044901063f0824c80770044452400d866e0802003c00d0e661c843948731007601540ee800706820d2c11686e50d22267467f9470800f0034399873100aa07742cf8721093a0e7402086890c32001a020c00d0e66015401d8041066e05ec15a89e680ab00ec052800d0e6601540328041066e4cd413e4065801a167c390802519361caa02ac03b001a167c394834106961b94012860e80831c8439486690f8500ee00680b501ba00ec0e08041093a153201dc0dd019a02d406380c1001a1ccc032803b01ce4c7402a818b1076290c79a903906063e9a073c7210e5200940f280570d6a001a02ac59f0e66015434e403b81ba02d406392ab01820034399806500760156331875f1f82015201dc59f007600940c5869c8077167c39987291076290c01d82130c1d037605a800d0e661cc403280dc819b02d400687330e62019406680dd840a0e8c45e40cd816a031c00687330e62488c8a880cd232e0704020854c816b00343998731225a02d406e875d22a20034398873303ba039c06e405784e2015c4de40e78cba1d742cf87210e52127434e8cff116226f206ec00d009e0374344868c81bb00343908729024207cc2cf85b70b1102d600687330e6207742cf80b4818300342cf87330e6203040ee8421016b17ec05a8663226a3a9c2db8198816b17ec00687330e421ca49788f23050e02d409091971af102d62cf865d01690306032804f0892031c0068733004a0304303800d0c960662066c59f117a326c8a840c1868a44e406040c7801a167c97a891f25e2198c05ac23d1d4d000e001878e812f000c3e240559486) (q (ReplayFast.packedGroup 6 0x42c3288439191649dc34f84c507c64d04404410b800229a2082c71301df18e430840d58e2627dc06a810500c2184206ac76d00d2000438980ef25a6295419f86b5047235d43bd88c90dca1a7c1209234800b000453580570872255c00085cb185601840858a5312522a1c00283f7152613040789277151e0edc0988e5901aa0ab2085cc2b00c2042c48d8a4707ee292c26080f124ee50fc524410b80c219d448e8a5f07ee298c2609277287e2982083c3fb1f41036e083836f00d2036c4cf85cb067e040c0aa89f7064e00045348773251a21ea083c36f020b000448e41038002295206dc6c306de036c03440fb8ed619d40818ea50c7e1d0407d41038cea1d143a1883708b103ee8e6871881ef19d436740f1934a4dd2076c12909fe068c13f40cb8cde3292029c05900a502de17f86c92891028639080ca812f02dc05c89aa811f00a404b9139087a023c9d74097811e00a439b8731000e025c2cc814705e6032411c917925e6028204bc029000e023c39b872d012e17ec37280c90143108498e4097811e02846d287370e4a1cb44ff8617014200a4003873124ee03b417985bf010e1c740e4809712e22b3c5638ac5136e0c347278acc81db0d6c31b40a18052001c04787370e5a1c9439886510c120634303818b019227fc7e093f1263a021c05c8f2f0269023e392872d011e028403280f68143028414f87250e5a023c03080070e6e1cc42ad88a3251e125c1528aa081431c94396808f00c200a400387370e6213fc30b885d1f824f34922931d054a2b4456789b70ede18f405d82ab118214ac0c2408f8b32042c01a40298e6e1cc4014872d011e156c4518497054a2b12047c72d0e4a1b542cc8ced0c8a192464d40298e5a1c9404780a10b3200a2050c55b0142192c30487250e6e1cb430389ff0dfa2b6c06680610882023c264852503163e7c020894d06610286220808f0e6e1cc42248871014210c47e0863511d62c0433840a18dfa112404784d309a2385c2928493096a233c1d995031d99023e050855b011d02860508649020d02863928644811f1cb4398885d17fe0bcc815818d1b561494249808f06a2233a047d52b08920ecc08487cc80cb029403d807700fa01843088871000e019475880ed065a02841119363020a040421085571356023c388826f02661b5c98e408f811e221409240ed80ee0e340c78ecd255a2622050c22302020b32047ccc10ef2088c030852b09820e642538101011d019675880a100c221dc03b8871014a01ec07680f104a20294268816300ca460a078d221088103b603088770c2201dc052807b04da031c34882f104a10286030887700ee029403d826d1d62134c0638251014249ba063c6110d6a09bc179409785f60be40e94093930e2b1c1958af6812326ac0d180e6811b25dc1154067854e0d42025c7df0c2101260db81c3087d00d632280298daa33b200fd4d91221006e7708edf1dca00d474840138b1a30d2005c01b0549000e950921f0b421fd4007800300161cbc3938803096a525c3ef400b800616843fa800f020618447088c8b0c4a0fa425a86530241000e00185a10fea00448a59363223249dc23680ed012220e40058013003e00a42ca83052a0a1c542b7889f249a1f644258dc304be3a1a014c1d30b26044c181813b0f5a1f54014804901f607f426a8bc1221d01266ed825f1e2900a6181933710ca0a7478a401f9072452c076936300060244005801324ee072400f8ef3083a490c86a401f88da03b401a8253165a0d44261834a8027007c0098e93083a490c7eb401f9d4210749218ffa802744640098e75083a490c79240138ade163474f841d24863fe2005c5a10fea004493b846d1bae002c74e8fdb1e52401469b81130cae1ea442180128017002c78d8303060a074a005d119078e002c0e48b0721be43740898ca5249a195c2ca87cf0faa4d6c4218889212a115410486f9265e1b1c8e188508017002c0e991171e26044c759400ba2320f1c2ca801f0226002c43e87ad1e221f542e2401f8cae44647428f8d053a097c11880e7003e0774742829d1355007e92687131d0a212c3e987ed0f9e1f6c14e859506fe32847a7801f1e6209dc1518626803f4cc431c81911bde0b2a009c45509520d42005c6570756044c8bb8d37033604e42f2819f18162dac0b385c500521f3c1c38843269a425422a84d5265e2f0442c8f070092025a001d27708da16843fa936301da452c04888390026444c7fe91111bae3e242c6830929e21f5c3d7800303ba002c86b40038122004c785914b1f1220e48898ffd061249dc23693630b421fd46eb80ed222253c43eb87af00961e7412f858d1b3e446492181510862441c0639071075202342118001070605a40b3812b003e01240338003012e16f41a8886710c6332c25a84c10aa62d7c3ef84e116c5002e78581a110fa04dc00583cd00d626e2009c091107203c47878e9b26c637540768f0d22963a0ca7887d70f5e097c184858d0b421fd4009927708da490c0a884310126065c0ee8b450a6e04dc088816b000e3b4476f81e9062214042af81208127054421280f10122490c78288391e1e3a6c9b18dd501da3c348a58e8329e21f5444487d70f5e1f3c40d83090b421fd4009927708da053c0a9850d0a3e1a145fa85710caa3b441ed80931b0e3aba0a9cec30002) (ReplayFast.packedGroup 6 0x2e4489410d8ca6041e39286090c0e095c08689ff068d03fe0bf8df0814f0a24276834e813f18341ec404b882e1c141fd400f80c2003a01bc0a501dd003e01b8077014a2c8401b8077001e10848c6854b014a01a41259415013e352c6f8804b083e27b2025d4790095027e0528a0b017e1a9a01bc107006d003e62d80a522de01dc034887716421c6c12694150446003c22f936120c900de03b861101fe4bfc4388877006e168c43b92ff01fe4a8430880a500ee25043998069049a09240628e29013d00de1269221247e4544a058440805b032400083951d8e49dc0168ebd05c6163c6288e79006e15842ad855f1d8a159423e93bb22f205645e092a50776135421c842d085e204467a813710863b2484a8ec2806f49dc224868101123b142b2803727760562044c65301121102016d277072a03240008959005a112434084410ca600dc7628089a6e614d43048607021a0e8426440379c862d5428b89d8805b000406492771d7a3724016839512b23b1c2ad8ec50aca4eec75f8089088a33d42128ec91b0211ec01b4089a7763afc2af855b0ac23af40168ec70b1e192c21c9157254a19047518011011204dc11488151d86029c73c81130749004e000855b1d8a0e54763855f0ac211b4260815f0c9610e40b0883926c6452c242815d1d923a346a58e791d86147c0094161800215944c794c90bf24a94320843f22f22b0419182731916184c18c81470e35057e2368001072a3b1c222861110e221dc212871302ba159475e83bd29fa3afc7648e8d18222bf440888190f0a1f646c08d171b92531475c415d90724d8c8a584851d923a346e48e7908ba3b0a09ec4c5098e49dc4ac938f02b104ee38086ff177a221a086c6090c0e0432037c771089101b64a2813b00de01b4481413b922e01ac4ae411d88723a2a08dc80d027d043e328864b0c0e18243bb80fd082e1c1475540bb812e241c05d887880eb19f44658b1f14ba01d44e340fd9c46414440683f10006412a078c0f1015903ee39986130bea1ccc4538c2a81eb182430386b10fbd03be0a0895901de0a4c4d640d593de25544f189f101aa27a2079cab704ba096c6ec40d98c2a03d205fc0bf000e036428d8a1881b3036450740df99a218440128c2a81b3286428a8a131432036426380df0982285c4ad8a11122608643b489f90cea459c0358a0a81bf131c19b40d99432036428a8a1281b3018406f80f301b203ec28d8a9e81f701842f340f381e6285c06cca190876131406f80610a3606b406c8a2881e7037c079851b141d03ce06f84ff017e28b408e85071466062451186c3043e01841db91872a76501a06fca19098e01841c884c712c2018450a8a17066e03ec4fc40bf934e02fc28f8a18817f373c05f8a1281b3286c0c98a2512ba289c06c840e817f02fc03089a70a1a147450784c7230e018443b84ff141601a405282230f560a846b7906524ee4a848a58485098e49b499f8508817f269c28e8a0f12b6269c28e80bf098e282c2608a11122601ac50a810f142e0e443b7833722d102fe507891314162a94260895b142203cc21c8a0c816739e476484811d79005600a80b3012a041c09e4095804a133a00ac095093a07340e781b5023602fc07e874b02be0052059c1b30166130c04a80bf01fa0d92059c1b3039a073c0da81c1192204ec05980bf01fa10fc7cd80df0d9a0052010c06920ca0082097c04d065d049e043812f039224bc48e8381120d03b60939122815302a4076413b83ea04ea06bc35301ad056e064892282a7010c231405da2e601720a8ce770691053e01f8dd682931d743f74143872a50d20a0c0011f3901c60388aee827708141e7413980022c1209bc66d0d6d04d62fd829a815702a405541338cca203a098d4551d7104ae0958679135104ae04b89270176243200fc01f29ba27ea092c3f10ad904461c780070719042e3ad87e8820f01840a4410586e20a6420a40f9a84a1122077cfab1bee0fcc7d940db8efa243a051cd2904e101163de87d3089e0b22002c0691f82011432880db0b962ebc07785e30bbe21ec00280a3028503be03480450ca2036c6ba82390002011432880db133e03e42e5814113560c7c09482430205036e034804506de2ebc2e580011f82003c52e80050b6609440a18bb70d6a178c285404580d200f4138804503663e6a022c03d00d209c47e08045068a396c1208d75051603ba022c03d00d209c407c8141008a131c2618351020a062c06d8d74820b00041cb810681f3021c07bc00701df00042e58baf14da00144ab4033872a09c2013c03319ee37fc0138e9481af2d2474a802f1e4103563b6800501ae4b4c99080d510da13e430a8a5501f2034411c8a3881af1c4c0778a6900c2247206ac175264100160828675067200141e98001020a001410d80d5067219d43b48373123a4c9c9f4827901521d0407680d6800b00040028a6681ab01840008a69020a0ce433a8001000a17bc533400581aa000498e81050ed219d4002810b14c613045308a690262171c07b81e3115601ac448891d06de28e430f8f4c8217041433a87690002035498e86a9095a22b41e487bb14be1e7c21d891c800b19d47e080010e2601843bf80050e3e03241cb83fb10f23bca082c0d51f2d02b636980ac81ab03542638001020a146c530410581aa131c0008713020a)))) (q (q (ReplayFast.packedGroup 6 0xb40038e111916008400485a10c4a0aec013865300321fc2009d2a10013009401d802d000e3844645802100c2012c01c80090ca6192c009801501be331c06e82748027003c010802d004e001c6458e1100760094028804b00720024022865111ee018431c825313da050404d8c1115ea11b41dd88130f0e158c33a8ab51296199c05c801316c500e601680071c22322c02580510076009c00780211486194447b80070c72094c0228a7914f6417c83d8fb5007208cc94187d10a361e1c83c838920ce094418c83e7018a10cc3da40458ca2012413a8cd912760fb402289788093194403092db20ca048c128831907ce189c076843300910146010806104060062004c02515a200b40038e111916012c01d800f0042194403082530012005400c89ed01364b6c0778ae100a1002601680071c220084030800900a6331c6b14053804a00b40038e111916012c01d800f004219440308253003227b4210809b13ba1204028839f008b287c022405192623ada022c3e707d210e421984af00a10026012802d000e3844645804b0076009c010865100c201140048019084203bc03f839f1cce287c91d9391087201460df930a80131944030805112564194033800880a3001c03081ab06ea24ac4064045804a2b4401680071c22322c025800f0042194401d88f7032e0184129805d1f1624c457080b3202e3ed413d8291041900960078021005a001c6458027004a0cfc00c8250807703dc0164027808a003c010865104d24edc22080250ab6011402d8021001e09a4a008651005a001c6458e1100962c4c31594c9032e094c32993b708821a9436f8221098e131414781d7007609ac0ed92e100a23eb401340519632255c08b4045a44217ec0078269047a08e4010843900b618ac016800700c20c9c708804b0ca6396c01286a50dbe01440e58f5d0bda0d442578053008a0a1c1ba8d7906ce08dc0008b2a808b001c328863908ae469c0ee812900ea045c000804480eb0eb43de405b805a001c04f40278cee20d4045802720ca19dc4138e690fae1e7405e83831ca202ac20d898480a708e43238350808b15941298027050a2df41d682a3045e1444022401980420064007823b047e00b40038c8b1c22194c325844104421b7479c828e8033005c00780211d6208ec979823f00c6016c00c802d000e38446b186510c520ddc21b85770b4244c4082811106ea10847d0404ba5ce1b64637402d8042003c029818b00c203243048607010e192c025802d000226ac05686d300ea1474042812b012e03d409340858042192c742855b011101d6010800f00a6062c5a5802d80420184029800f0316032404380750d4239e401686d280eb008402986090c0e003c0c592770c96012c0438d730112359a029c02100c219441cb83fb010a027c03a80530872322c73380a720924144a4e813e814f0fec1cb800114ba00044d58e670cfe0d14167936b098e14740ad4075813e00841fd83970ca201d421c9401023623944ab40758042027c03083fb072e03243288075017635fa03ac06100e9027e010865316b63ce40f940858042194c0428b5b063607ca042c02107f60e5c32880530872322c042904920a2046c09f83ed1cce412a042c0210c96003c3288053191610e43298061067e1c7c1fd8397019200044ab89ab01e20474260855b059e45e47338ee9094e4a9428f8c89075a294a029c32700a600044d58965175e27dc0b88a6c80a7008403083fb072e032405d8eba8097077c05040218096008422440519f321aaa025c0530b3e008422080e119ea18341378c9b029210da01bc37300961ce2010c0370c22013c028859f0b4202143bc855b0e72012c382883d0ac2330406485790b16003c12980210d86131c262833f01f2049c3c087cd05b6072404b8eed16fa0ebc1d680ca804300dc308804f00a2167c04287790ab61ce40258021010e1c740e44085806e184402780510192168439b80851b221112042c6111e721f7a028c0370b3e014a01bc0510c221de464d809f10ee0aec01b812080a30144029c0a7001d014630785f90c22013c3bc8c9b265602140648445026a084c20b92211aea3aec44789a911e61114028871101fa014c96d8402810b03ec0078085014f01947cd40858c22183c2fc8737009e4cac0648445244235d404292770ac9021630786110ef2131c0f9803786360d12010c7c90a56013c3bc800f019233c42d0804b068a08e46ba81a6801f0d2c01b84c7006e029c027800f010e49dc0648069010a008426286eb0ab6030406a8d731631035643b8c5b00d204f2060d27718b6102c55286a113522c8c233893e814f008430840958bf6047a010c651014a00dc3bf80690c9610e42ad8d9706960d048f19401098e025435286e524ee00840538564806f00dc0078448806f0d2c0608b61014a00dc07f800f021a01a43258653004a352c1a080d50fba001c087888e81ab02940f98b5b083e225201bc6530c96003c086812103e602945b0810701aa2d6c1a5802500d2258450580371f3203f2086c6df0c41041e03486070c1203340038281154a06743ef837b1d75030632981071916192c086915d2896125c36f82b310c2132c06087b4821b0434034865316c2003c052834b068200943728b5b02f2054450589e702ba25620a8cd4b02a2290c05c892e82bb) (q (ReplayFast.packedGroup 6 0x9d41df9273001a00fa00bc01b098e01a4021801d014a001c6b38009002e00d471040438dae007c8d680a0807f00fc02140538012023a028c00b19e900a60048028809b0864311404380861bc2022c00b196900f601e8044806700cc034404b898e006a024c0991725011e0058876804300240238976800b00148a1401f80160082006c00d003d011e00682e2808b00340a2403b801a26a201cc00d00a900d6006806c806700347c94031801a3e02017c00d1ae900b60069422805700340644027801a2472010c00d08890076006800b275d006e006800b0891006603c80db245d003e308800b8036002c01180cd0ca200240c686070c1210e432986290502134c3a6818b014a0074034807911bd002e00d84390ca618a400c800b2a8210dc0748c8b001e1d5412888b10579003e00c801b00165504314843703ee081404a8c8b0042008c00484390ca20b0c2698b09001e0e5c0a54021803600243148019001610dc0fb80e903fe5504328806127be09c4645871a8017006c01180270042094c2fc84390ca6194403080090c26167c0a380831256015c451846d0016223c4ab8ebd1d1a25dc6a1400b8036194c2fc86130b3e01840048021028e008c3288083004e24ac00c805700c2002c0ac89771351002e217862900c2015c1cb805500162eba013c02104a6006c2fc84390ca218a400c80610012008c309859f028e020c8bc802712ae12f4046402780c245e420a892b00224f0c3628527072e0fec6074021814a007400d84390ca201841fc8009069227a448a8a23143a02e410e8515254e156200dc01b004201849b180731c72255c1698564803700849b1806100120b8c0398e3905a6035c013801b0aca2df402b8001135600ac43c8ef880570d842b280010ca21c5c329864b003218e428f850d00563bd477385ab02321b0c70d810b0eb6020424394ff152d00ae20e81a31ee9009e32880611c720b4c039936300321c5c01383ed1cca106c78040278e2e107c20c83ed1dfd008600480210642007603480230039008601086510012009a00ec8cd0033500400e8061172210cc9dd8351096a10e49b185bd143e016496d802b0012006430d802d0a7206fc02b82a5175e2de2016c01d26c600ac02c806125b616f41a884b527762e4400c861b001200b45bc8001071e0a94521402d803a0d4425a80090ca20b145c893bb26c600ac1ba838f13062caa00cc6510c52018400480190aca0004161931c803b0074010c65100410076314801d00121664327803518ea17dc36886bb227d0076a0a84390c5200ac03080091a3638a41a885fb096e12bc1ef913f064a194c9dd812105aa1b2c1b1859f080218ec03482c3069213dc50b801d25762a92015c609280218a40318759042d009e1a48a0a804b00a4008400d872a00240328271001201840348025001a031c131402580ca002403480250046242a012c00902f5008e41c8002803b002409840118ea217e4682801d003600444e78c3a803b255c46f401b8ea217e400d806100ee0424080826d014a01ec03e835f004a10ac91088df12ae009c76c860f04a615d42bc859f2162111c0618251004600c400e840d0616460c83f846b197a0454855402580361d44136807709b64eec0128ed904da42bc81d844111664a942fc80a500f601f41af8ecd04a6040408480611f8200ac38184ed25d2305c85590b11f8e00c49f78e0b00461f3c185907f00e21fcc168402b8abe201409083231581009646c802712ad006e3a882d30ea210ac00c826d00360094013c8db083e065485940258032006c43d88d88033194431c875108560064012841f1d223ae476d83291dc500968218fcd21660ca485f40198ea210e432886390856429c85785ab2076000417180e71db200bc85687510bf245e420a80190152001c04080e3094e4c1c7e386c30231006e8568ed900de006681d82e300020242008c75120764eec46789568007487c0019363254200241ca927726c212140a78011003202bc7358e0504ba38ea008c3950071000e93b839500364d8c8a5800325420024236848509264d8400880251f9a265c0164025a23200240158025200a009c803402b80123cac794802784ce00b2012c16b0602009474d8fff1fde205c13383f1025d0096180816b0b72172480184d509ae2f047fc401b872a00244cb94fb003649da010c00904e1006e9b18009003600cc05f401b8926006c0048025004e00841ca9116804f0e548884025872a42fa010c6570b2a124c236801b229602d44cc82350e261f5444486830d8600847c6814302d64d6a010c5a10ca23a5a00dc02b26c6452c00192a1001216fc12f8591007653ec93b846d0926009c9b080250042195c00d80b5046a4d245ce401b81ce006c0588c348077097c2df936300730024016c271017d009e8609103024a074a010c0250042039c7bf83f1016d00861138ca500421f3a012c153217602dc87f40218756044c2dc8783009a42ca00cc0f30af5005e5638cdd141d00564db89530656270a009c12d01cd003e074842701ca3b5a004c02d000e002499e85a10042003c01392f50076167c2fd8283069a4bcc00e801715fe3844645865100c2194c32591790fe209446b18df506ba510401c809d02720534720822101da110426884d3158a288425484af08da0fcc02340098026) (ReplayFast.packedGroup 4 0x25da017c0e7000b001c8b28005010d00b6011800911bd00867178e2508f64ada005c00b0065007600580308027002c01740058036002c003802b000a002400f80470982131c5db8f9f005e00a401083fd04e20074979833709b5001638180050f92006a002c007005a002400d84c7091200a400085cb13564c740028012805b14949948110805300244bb4019869209c400c80bf1d01007647f820b00390096012800e803b00740118e36803b0074014800e803b003c1da80110036013c01540158012007400380430096006c00a91e90ab6172c6b38986802b003439b804305e6012c003802b0006004404b80931596005200ec01d000e010c3ba801b098a131c01c855b005a273406981571392272c043871d009a033c06889b30c6a04dc108402d8036131c00e806b000e00b401f81ed0e3a00d201fc03f0036131c262801d000e2b2438e8157009900fe00d8007098e131400e806b008604b4043803f0656014c0268157018a2be2029c007005a07b401ac03502dd00fe00e806b02ee00d606c87b8803b002c00e800100d6290c034802f0472040c0aa8007005a00343ba812d065604440b687050f6600c43fe94da803b000400389aa802f488400f400d8012003402187750276014c39c400d80d2010c003801b098e33042628087002e))) (q (ReplayFast.packedGroup 3 0x28a003c00114c1000e1e18001809e001c00089ab00d2000c0218baf0b96004c98e812d04720d1401740078006010c295804f0056001498e802c8007013c0158003098e0024002931d00490016007801b0ab600240008023000e00ac012801b000a159468893bb0032131c9e6803b02b100660008023000e00ac2b28d1100520024012801b000a006401e8d73158d00a6003802b0002008c39880510ac900160008005025200a40008005006200cc0048fa680670004002803300620c0c00490388067001c015800500021cd4016803185f20bf43998fa8800b0014004800101ce00c478c82f70e660722018c0090002) (q (ReplayFast.packedGroup 2 0x3c2ad8005001a00043bc804f001200ac93b8045000600dc008804913aa2b1a002c005000249dc39387330ef2001c0098e0f0082005c00a8561087e00043bc801d001604cc25c805f0de6397200bc0eb003d004e00a8017002500560028009009e000493b8733000e045c6b9950b0042082c0138a5d002a) (ReplayFast.packedGroup 0 0x36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37365 : (runProg 6 (evenMask 217) (s37365,get4 s37365 0) p37365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6657 := (m.poolC false [40, 45] [30] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h83 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have good : Claims4 f s37365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R Z7282 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R Z5229 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1879 38),Z6070,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2743 113),(R Z6755 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3794,Z7575,(R Z190 u100 100)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5392 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2156,(R Z6211 u82 82),Z2156,Z2156⟩,⟨Z2988,Z6892,Z2988,Z2988⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4740 u32 32) u76 76) u96 96),Z7791,(R u104 Z386 104)⟩,⟨Z1304,(R Z5611 u100 100),Z1304,Z1304⟩,⟨(R u38 Z2350 38),Z6435,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3152 127),Z7005,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1517,Z5956,Z1517,Z1517⟩,⟨(R u113 Z2532 113),Z6586,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3316 u96 96),Z7142,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,Z7435,(R u65 Z32 65)⟩,⟨(R u79 Z788 79),(R Z5275 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z6104 u82 82),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u63 Z2824 63),(R Z6794 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7639,(R u65 Z237 65)⟩,⟨(R Z1101 u54 54),(R (R (R Z5420 u32 32) u90 90) u96 96),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2180,Z6310,Z2180,Z2180⟩,⟨(R Z3017 u90 90),(R Z6916 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4791 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u83 Z1382 83),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2377,Z6470,Z2377,Z2377⟩,⟨(R u118 Z3208 118),(R Z7043 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z688,(R Z5057 u86 86),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5984,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6658,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3393,(R Z7199 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z7506 u88 88),(R u65 Z66 65)⟩,⟨(R u83 Z952 83),(R (R Z5328 u86 86) u90 90),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6136,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R (R Z2882 u40 40) u54 54),Z6828,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨Z284,Z3882,Z7684,Z284⟩,⟨Z1198,(R (R Z5522 u90 90) u100 100),Z1198,Z1198⟩,⟨(R u108 Z2269 108),(R Z6354 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3068,(R Z6951 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z503,(R (R Z4857 u32 32) u96 96),Z503,Z503⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5744 u32 32) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6504,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7091 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,(R Z5114 u90 90),Z708,Z708⟩,⟨(R (R Z1761 u100 100) u102 102),Z6016,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2655,Z6708,Z2655,Z2655⟩,⟨Z3455,(R Z7224 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R Z7531 u88 88),(R u65 Z129 65)⟩,⟨Z987,(R (R (R Z5366 u32 32) u86 86) u96 96),Z987,Z987⟩,⟨Z2122,(R Z6182 u82 82),Z2122,Z2122⟩,⟨(R u113 Z2946 113),Z6857,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4472 u32 32) u96 96),Z7731,(R u79 Z335 79)⟩,⟨(R Z1287 u81 81),(R (R Z5550 u90 90) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2318,(R Z6391 u88 88),Z2318,Z2318⟩,⟨Z3108,Z6978,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),(R Z4936 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z5782 u100 100),Z1490,Z1490⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6548,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3259 127),Z7115,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z5186,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R Z6047 u88 88),Z1809,Z1809⟩,⟨Z2684,(R Z6734 u88 88),Z2684,Z2684⟩,⟨Z3530,(R Z7248 u82 82),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z7398 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R Z5248 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,Z6080,Z1897,Z1897⟩,⟨(R u118 Z2790 118),(R Z6761 u82 82),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z194,Z3823,Z7587,Z194⟩,⟨(R Z1075 u81 81),(R Z5399 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2166 108),(R Z6220 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2992,Z6900,Z2992,Z2992⟩⟩,⟨⟨(R u104 Z397 104),(R Z4758 u100 100),Z7805,(R u104 Z397 104)⟩,⟨Z1308,Z5650,Z1308,Z1308⟩,⟨Z2355,Z6446,Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z7013,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1526 u32 32),Z5960,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6591,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3323,Z7159,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,Z7444,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5295,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R Z6115 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6800 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3861,Z7644,Z247⟩,⟨(R u83 Z1167 83),(R (R Z5457 u32 32) u96 96),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2189,Z6316,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6936,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4798 u86 86),Z459,Z459⟩,⟨Z1396,(R (R Z5728 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2384,Z6480,Z2384,Z2384⟩,⟨(R u118 Z3214 118),(R Z7049 u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z692,(R (R Z5074 u86 86) u90 90),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5992,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),Z6664,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,(R (R Z7204 u82 82) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R Z7512 u88 88),(R u1 Z89 1)⟩,⟨(R u83 (R Z964 u81 81) 83),(R (R Z5333 u86 86) u90 90),(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6147,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u118 Z2886 118),Z6835,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4008 u32 32) u96 96),Z7693,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1207 u32 32),(R (R (R Z5536 u32 32) u90 90) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6363 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3086,(R Z6958 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4865 u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5750 u32 32) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6522,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z7097,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z712,(R (R Z5140 u32 32) u96 96),Z712,Z712⟩,⟨Z1770,Z6026,Z1770,Z1770⟩,⟨Z2665,(R Z6717 u88 88),Z2665,Z2665⟩,⟨Z3463,(R Z7229 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z158,Z3759,(R Z7540 u88 88),Z158⟩,⟨(R u83 Z1004 83),(R (R (R Z5370 u32 32) u86 86) u96 96),(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨Z2134,(R Z6188 u82 82),Z2134,Z2134⟩,⟨(R u113 Z2955 113),Z6870,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4532 u32 32) u96 96),Z7738,(R u79 Z344 79)⟩,⟨Z1292,(R Z5569 u90 90),Z1292,Z1292⟩,⟨Z2329,Z6406,Z2329,Z2329⟩,⟨Z3112,Z6983,Z3112,Z3112⟩⟩,⟨⟨Z576,(R (R Z4944 u76 76) u86 86),Z576,Z576⟩,⟨Z1494,Z5819,Z1494,Z1494⟩,⟨(R u49 Z2514 49),Z6558,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7120,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5198 u86 86) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),Z6052,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2695,Z6738,Z2695,Z2695⟩,⟨Z3538,(R Z7254 u82 82),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7402 u88 88),(R u65 Z20 65)⟩,⟨Z758,(R (R Z5262 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1919 u102 102),Z6090,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z6781,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3829,Z7604,(R u1 Z207 1)⟩,⟨Z1081,(R Z5404 u86 86),Z1081,Z1081⟩,⟨Z2172,(R Z6230 u82 82),Z2172,Z2172⟩,⟨Z3003,(R Z6905 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z414 1),(R Z4770 u90 90),Z7837,(R u1 Z414 1)⟩,⟨(R Z1366 u19 19),(R (R Z5660 u32 32) u96 96),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨(R u38 Z2359 38),Z6454,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3175,Z7031,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5970,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6600,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3335,Z7171,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R Z7490 u88 88),(R u1 Z41 1)⟩,⟨Z886,Z5305,Z886,Z886⟩,⟨(R u104 Z2009 104),Z6122,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2849 127),Z6814,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3868,Z7651,(R u38 Z256 38)⟩,⟨Z1183,(R (R Z5462 u32 32) u96 96),Z1183,Z1183⟩,⟨(R u108 Z2218 108),Z6327,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3049 127),Z6942,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z475,(R (R Z4816 u90 90) u100 100),Z475,Z475⟩,⟨Z1403,(R (R Z5733 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2393,Z6492,Z2393,Z2393⟩,⟨(R u118 Z3220 118),Z7078,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z696,(R Z5084 u86 86),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5998,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6690,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R (R Z7211 u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R Z7519 u88 88),(R u1 Z103 1)⟩,⟨(R u83 (R Z969 u81 81) 83),(R (R Z5337 u86 86) u90 90),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z2104,Z6158,Z2104,Z2104⟩,⟨(R u118 (R u104 Z2897 104) 118),Z6840,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4257 u86 86) u90 90),Z7702,(R u15 Z308 15)⟩,⟨Z1259,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1259,Z1259⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6368 u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3096 u44 44),Z6965,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4907 u76 76) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1470,(R Z5768 u100 100),Z1470,Z1470⟩,⟨(R (R Z2475 u40 40) u44 44),Z6534,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),Z7104,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z716,(R (R Z5144 u32 32) u96 96),Z716,Z716⟩,⟨Z1783,Z6031,Z1783,Z1783⟩,⟨Z2669,Z6722,Z2669,Z2669⟩,⟨Z3489,(R Z7237 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z162,Z3763,(R Z7553 u88 88),Z162⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5375 u86 86) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2142,(R Z6195 u82 82),Z2142,Z2142⟩,⟨Z2965,Z6880,Z2965,Z2965⟩⟩,⟨⟨Z365,(R (R Z4543 u32 32) u96 96),Z7755,Z365⟩,⟨Z1296,(R Z5583 u90 90),Z1296,Z1296⟩,⟨Z2340,Z6412,Z2340,Z2340⟩,⟨(R u108 Z3116 108),Z6989,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1499,Z5839,Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6567,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),Z7127,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5207 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1828,Z6059,Z1828,Z1828⟩,⟨Z2700,Z6745,Z2700,Z2700⟩,⟨Z3551,(R Z7262 u82 82),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7422,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R (R Z5267 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1929 38),Z6099,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2808 63),Z6789,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,Z7629,(R u65 Z226 65)⟩,⟨Z1088,(R Z5412 u86 86),Z1088,Z1088⟩,⟨(R u108 Z2176 108),(R Z6295 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3013 u90 90),(R Z6909 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4781,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u83 Z1375 83),(R (R (R Z5710 u32 32) u96 96) u100 100),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨Z2364,Z6459,Z2364,Z2364⟩,⟨(R Z3199 u54 54),(R (R Z7039 u82 82) u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z676,(R Z5037 u76 76),Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5978,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6619,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3359,(R Z7191 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R Z7501 u88 88),(R u1 Z45 1)⟩,⟨(R u83 Z948 83),(R (R (R Z5316 u32 32) u86 86) u96 96),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R u104 Z2064 104),Z6131,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2859,Z6820,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z263 38),Z3876,Z7663,(R u38 Z263 38)⟩,⟨Z1189,(R (R Z5511 u90 90) u100 100),Z1189,Z1189⟩,⟨(R u108 Z2225 108),Z6339,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3057 127),(R Z6947 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z483,(R (R (R Z4849 u32 32) u96 96) u100 100),Z483,Z483⟩,⟨Z1410,(R (R Z5739 u32 32) u96 96),Z1410,Z1410⟩,⟨(R Z2398 u102 102),Z6498,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3226,(R Z7085 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z704,(R (R Z5105 u90 90) u100 100),Z704,Z704⟩,⟨(R u38 Z1725 38),Z6007,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2634 113),Z6699,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3436,(R Z7216 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R Z7525 u88 88),(R u65 Z118 65)⟩,⟨Z983,(R Z5348 u86 86),Z983,Z983⟩,⟨Z2109,Z6168,Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6847,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4272 u32 32) u86 86) u96 96),Z7720,(R u15 Z320 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5545 u90 90) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2302,(R Z6380 u88 88),Z2302,Z2302⟩,⟨Z3101,Z6972,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R Z4925 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,(R Z5772 u100 100),Z1480,Z1480⟩,⟨(R (R Z2479 u40 40) u44 44),Z6539,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3255 127),Z7109,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z720,(R Z5150 u100 100),Z720,Z720⟩,⟨Z1788,(R Z6036 u82 82),Z1788,Z1788⟩,⟨Z2673,Z6728,Z2673,Z2673⟩,⟨Z3496,(R Z7242 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z167,Z3771,(R Z7563 u88 88),Z167⟩,⟨Z1046,(R (R Z5380 u86 86) u100 100),Z1046,Z1046⟩,⟨Z2146,(R Z6200 u82 82),Z2146,Z2146⟩,⟨Z2981,(R Z6887 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R Z378 u40 40),Z4657,Z7765,(R Z378 u40 40)⟩,⟨Z1300,(R (R Z5602 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2344,Z6420,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6997,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R (R Z4976 u76 76) u90 90),Z618,Z618⟩,⟨Z1507,Z5918,Z1507,Z1507⟩,⟨(R u113 Z2527 113),Z6572,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z7133,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6751 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3560,(R Z7269 u82 82),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7287 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R Z5232 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,Z6071,Z1885,Z1885⟩,⟨(R u113 Z2744 113),(R Z6756 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3797,Z7577,(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5393 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u108 Z2163 108),(R Z6212 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2989,Z6895,Z2989,Z2989⟩⟩,⟨⟨Z390,(R Z4744 u76 76),Z7793,Z390⟩,⟨Z1305,(R Z5613 u100 100),Z1305,Z1305⟩,⟨Z2351,Z6436,Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z7006,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1518,Z5957,Z1518,Z1518⟩,⟨(R u113 Z2534 113),Z6587,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7144,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3649,Z7436,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z793 79),(R Z5276 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),Z6110,(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u63 Z2826 63),(R Z6795 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,Z7640,(R u65 Z238 65)⟩,⟨Z1129,(R Z5424 u90 90),Z1129,Z1129⟩,⟨Z2181,Z6311,Z2181,Z2181⟩,⟨Z3018,(R Z6932 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4792 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u83 Z1387 83),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2378,Z6472,Z2378,Z2378⟩,⟨Z3209,(R Z7044 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z689,(R Z5059 u90 90),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5988,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6659,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,(R Z7201 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,(R Z7508 u88 88),(R u65 Z68 65)⟩,⟨(R u83 Z960 83),(R (R (R (R Z5329 u32 32) u86 86) u90 90) u96 96),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6138,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R (R Z2883 u40 40) u54 54),Z6829,(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨(R Z294 u86 86),Z3883,Z7688,(R Z294 u86 86)⟩,⟨Z1201,(R Z5525 u90 90),Z1201,Z1201⟩,⟨(R u108 Z2271 108),(R Z6356 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3071,(R Z6953 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4858 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5747 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6512,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7092 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z709,(R (R Z5116 u32 32) u96 96),Z709,Z709⟩,⟨(R Z1762 u100 100),Z6018,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2656,Z6713,Z2656,Z2656⟩,⟨Z3458,(R Z7226 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3741,(R Z7535 u88 88),(R u83 (R u65 Z130 65) 83)⟩,⟨Z988,(R (R (R Z5367 u32 32) u86 86) u96 96),Z988,Z988⟩,⟨Z2130,(R Z6184 u82 82),Z2130,Z2130⟩,⟨(R u113 Z2947 113),Z6859,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4516 u32 32) u96 96) u100 100),Z7733,(R u79 Z340 79)⟩,⟨Z1289,(R Z5561 u90 90),Z1289,Z1289⟩,⟨Z2319,(R Z6399 u88 88),Z2319,Z2319⟩,⟨(R u108 Z3109 108),Z6979,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5785 u100 100),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6554,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z7117,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5194 u86 86) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1812 u100 100),(R Z6048 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2688,Z6735,Z2688,Z2688⟩,⟨Z3531,(R Z7249 u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R Z7399 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,Z6085,Z1911,Z1911⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6763 u82 82),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3826,Z7589,(R u1 Z200 1)⟩,⟨Z1077,(R Z5400 u86 86),Z1077,Z1077⟩,⟨Z2167,(R Z6222 u82 82),Z2167,Z2167⟩,⟨Z2994,(R Z6902 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R Z400 u88 88),Z4761,Z7807,(R Z400 u88 88)⟩,⟨Z1341,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1341,Z1341⟩,⟨(R u38 Z2356 38),Z6448,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3164 127),Z7023,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,(R Z5962 u82 82),Z1536,Z1536⟩,⟨Z2541,Z6592,Z2541,Z2541⟩,⟨Z3324,Z7162,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z7450,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5296,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),(R Z6116 u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),(R Z6802 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z250,Z3862,Z7646,Z250⟩,⟨(R u83 Z1168 83),(R (R Z5459 u32 32) u96 96),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R Z2212 u44 44),Z6318,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3025 63),Z6937,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z460,(R (R Z4802 u32 32) u96 96),Z460,Z460⟩,⟨Z1397,(R (R Z5729 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2386,Z6482,Z2386,Z2386⟩,⟨Z3215,(R Z7050 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z693,(R (R (R Z5077 u32 32) u86 86) u96 96),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5994,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6670,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3413,(R (R Z7205 u82 82) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3704,(R Z7513 u88 88),(R u1 Z90 1)⟩,⟨(R u83 (R Z965 u81 81) 83),(R (R Z5334 u86 86) u90 90),(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6836,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4080 u32 32) u76 76) u96 96),Z7694,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1208 u32 32),(R (R (R Z5537 u32 32) u90 90) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6364 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3093,Z6960,Z3093,Z3093⟩⟩,⟨⟨(R Z510 u90 90),(R Z4867 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5751 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6530,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z7098,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z713,(R (R Z5141 u32 32) u96 96),Z713,Z713⟩,⟨Z1773,Z6027,Z1773,Z1773⟩,⟨Z2666,Z6719,Z2666,Z2666⟩,⟨Z3465,(R Z7232 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R Z7542 u88 88),Z159⟩,⟨(R u83 Z1005 83),(R (R (R Z5371 u32 32) u86 86) u96 96),(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2135,(R Z6190 u82 82),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6871,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4536 u32 32) u96 96),Z7740,(R u79 Z346 79)⟩,⟨Z1293,(R Z5571 u90 90),Z1293,Z1293⟩,⟨Z2330,Z6408,Z2330,Z2330⟩,⟨(R u108 Z3113 108),Z6984,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z579,(R (R Z4945 u76 76) u86 86),Z579,Z579⟩,⟨Z1495,Z5824,Z1495,Z1495⟩,⟨(R u49 Z2515 49),Z6559,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z7122,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5200 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,Z6054,Z1817,Z1817⟩,⟨(R Z2696 u100 100),Z6739,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3546,(R Z7256 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7407 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R (R Z5264 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),Z6091,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6782,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,Z7611,(R u1 Z213 1)⟩,⟨Z1082,(R Z5407 u86 86),Z1082,Z1082⟩,⟨(R u108 Z2173 108),(R Z6231 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3005,(R Z6906 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4773 u32 32) u96 96),Z7839,(R u1 Z415 1)⟩,⟨(R u83 Z1369 83),(R (R Z5661 u32 32) u96 96),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨Z2360,Z6455,Z2360,Z2360⟩,⟨Z3177,Z7033,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5974 u88 88),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2549 49),Z6607,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,(R (R Z7188 u82 82) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z7491 u88 88),(R u1 Z42 1)⟩,⟨Z887,Z5306,Z887,Z887⟩,⟨(R u104 Z2010 104),Z6124,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2850 127),Z6817,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z257 38),Z3873,Z7656,(R u38 Z257 38)⟩,⟨Z1185,(R (R Z5463 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u108 Z2219 108),Z6335,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3050 127),Z6943,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z478,(R Z4819 u90 90),Z478,Z478⟩,⟨Z1404,(R (R Z5734 u32 32) u96 96),Z1404,Z1404⟩,⟨(R Z2395 u102 102),Z6494,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u118 Z3221 118),(R Z7082 u88 88),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z697,(R (R Z5091 u32 32) u96 96),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5999,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u83 Z2624 83) 113),Z6691,(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,⟨Z3432,(R (R Z7212 u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R Z7521 u88 88),(R u65 Z115 65)⟩,⟨Z970,(R (R Z5339 u86 86) u90 90),Z970,Z970⟩,⟨Z2105,Z6159,Z2105,Z2105⟩,⟨(R u118 (R u104 Z2899 104) 118),Z6842,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4259 u86 86) u90 90),Z7708,(R u15 Z309 15)⟩,⟨Z1260,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1260,Z1260⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6371 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3097 u44 44),Z6967,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1471,(R Z5769 u100 100),Z1471,Z1471⟩,⟨(R (R Z2476 u40 40) u44 44),Z6535,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),Z7106,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,(R (R Z5145 u32 32) u96 96),Z717,Z717⟩,⟨Z1785,Z6032,Z1785,Z1785⟩,⟨Z2670,Z6723,Z2670,Z2670⟩,⟨Z3491,(R Z7238 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3764,(R Z7554 u88 88),Z164⟩,⟨Z1023,(R (R Z5377 u86 86) u100 100),Z1023,Z1023⟩,⟨Z2143,(R Z6196 u82 82),Z2143,Z2143⟩,⟨Z2977,Z6882,Z2977,Z2977⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4544 u32 32) u96 96),Z7756,(R Z375 u40 40)⟩,⟨Z1297,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1297,Z1297⟩,⟨Z2341,Z6414,Z2341,Z2341⟩,⟨(R u108 Z3117 108),Z6991,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4969 u76 76) u90 90) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1500,Z5843,Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6568,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z7128,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5211 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1834,Z6060,Z1834,Z1834⟩,⟨(R u49 Z2719 49),Z6747,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7264 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z7423,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R Z5270 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1931 38),Z6100,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2811 63),Z6790,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,Z7631,(R u65 Z227 65)⟩,⟨Z1090,(R Z5413 u86 86),Z1090,Z1090⟩,⟨(R u108 Z2177 108),Z6298,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3014 u90 90),(R Z6911 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4785 u86 86) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u83 Z1376 83),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R u38 Z2365 38),Z6460,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3200,(R Z7040 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z677,(R Z5038 u76 76),Z677,Z677⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5980,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z6620,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R Z7192 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R Z7502 u88 88),(R u65 Z62 65)⟩,⟨(R u83 Z949 83),(R (R Z5317 u86 86) u100 100),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R u104 Z2065 104),Z6132,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2866,Z6823,Z2866,Z2866⟩⟩,⟨⟨(R u38 Z267 38),Z3878,Z7674,(R u38 Z267 38)⟩,⟨Z1192,(R Z5514 u90 90),Z1192,Z1192⟩,⟨Z2229,Z6347,Z2229,Z2229⟩,⟨(R u127 Z3061 127),(R Z6948 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z484,(R (R Z4852 u32 32) u96 96),Z484,Z484⟩,⟨Z1414,(R (R Z5740 u32 32) u96 96),Z1414,Z1414⟩,⟨(R Z2400 u102 102),Z6499,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3233 63),(R Z7086 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z705,(R Z5110 u90 90),Z705,Z705⟩,⟨Z1736,Z6008,Z1736,Z1736⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6700,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3437,(R Z7217 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3733,(R Z7527 u88 88),(R u83 (R u65 Z126 65) 83)⟩,⟨Z984,(R (R (R Z5352 u32 32) u86 86) u96 96),Z984,Z984⟩,⟨Z2110,(R Z6174 u82 82),Z2110,Z2110⟩,⟨(R u49 Z2932 49),Z6848,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4328 u32 32) u96 96),Z7722,(R u79 Z328 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5546 u90 90) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2303,(R Z6387 u88 88),Z2303,Z2303⟩,⟨(R u108 Z3105 108),Z6973,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,(R Z5773 u100 100),Z1481,Z1481⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6540,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3256 127),Z7110,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z721,(R Z5153 u100 100),Z721,Z721⟩,⟨Z1789,Z6042,Z1789,Z1789⟩,⟨Z2678,Z6730,Z2678,Z2678⟩,⟨Z3517,(R Z7244 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z173,Z3773,(R Z7565 u88 88),Z173⟩,⟨Z1048,(R (R Z5381 u86 86) u100 100),Z1048,Z1048⟩,⟨Z2153,(R Z6202 u82 82),Z2153,Z2153⟩,⟨Z2984,Z6889,Z2984,Z2984⟩⟩,⟨⟨(R Z379 u40 40),(R Z4733 u76 76),Z7767,(R Z379 u40 40)⟩,⟨Z1301,(R (R Z5604 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2345,Z6426,Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6998,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1508,Z5938,Z1508,Z1508⟩,⟨(R u113 Z2528 113),Z6578,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z7134,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5225 u90 90) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1873 38),Z6066,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6752 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3561,(R Z7271 u82 82),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R Z7289 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R (R Z5236 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,Z6072,Z1886,Z1886⟩,⟨(R u113 Z2745 113),(R Z6758 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3799,Z7578,(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5395 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u108 Z2164 108),(R Z6218 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2990,Z6897,Z2990,Z2990⟩⟩,⟨⟨(R u104 Z392 104),(R Z4754 u90 90),Z7795,(R u104 Z392 104)⟩,⟨Z1306,(R Z5615 u100 100),Z1306,Z1306⟩,⟨Z2352,Z6438,Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z7010,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,Z5958,Z1519,Z1519⟩,⟨(R u113 Z2535 113),Z6588,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7440,Z35⟩,⟨(R (R Z810 u76 76) u96 96),Z5285,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1977,Z6111,Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R Z6796 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,Z7642,(R u65 Z239 65)⟩,⟨Z1153,(R (R Z5432 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2182,Z6312,Z2182,Z2182⟩,⟨(R u63 Z3019 63),Z6934,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4795 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1390,Z1390⟩,⟨Z2380,Z6478,Z2380,Z2380⟩,⟨(R u118 Z3211 118),(R Z7045 u82 82),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z690,Z5061,Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5990,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6660,Z2594,Z2594⟩,⟨Z3395,(R (R Z7202 u82 82) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,(R Z7509 u88 88),(R u65 Z70 65)⟩,⟨(R u83 Z961 83),(R (R (R Z5330 u86 86) u90 90) u100 100),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6139,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z2884 u40 40),Z6830,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z295 u102 102),Z3885,Z7689,(R Z295 u102 102)⟩,⟨(R Z1204 u32 32),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 Z2274 108),(R Z6359 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3073,(R Z6955 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R Z507 u76 76),(R Z4861 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5748 u32 32) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6519,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7094 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,(R (R Z5127 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1763 u102 102),Z6019,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2657,(R Z6714 u82 82),Z2657,Z2657⟩,⟨Z3460,(R Z7227 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7536 u88 88),Z141⟩,⟨Z989,(R (R (R Z5368 u32 32) u86 86) u96 96),Z989,Z989⟩,⟨Z2131,(R Z6186 u82 82),Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z6860,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4524 u32 32) u96 96),Z7735,(R u79 Z341 79)⟩,⟨Z1290,(R Z5567 u90 90),Z1290,Z1290⟩,⟨Z2326,(R Z6400 u88 88),Z2326,Z2326⟩,⟨Z3110,Z6981,Z3110,Z3110⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z4941 u32 32) u76 76) u86 86) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,(R Z5788 u100 100),Z1492,Z1492⟩,⟨(R u49 Z2510 49),Z6555,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),Z7118,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5196 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1813 u100 100),Z6050,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2691,Z6736,Z2691,Z2691⟩,⟨Z3533,(R Z7251 u82 82),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7400 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z755 79),(R (R Z5260 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,Z6087,Z1912,Z1912⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z6779 u88 88),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3827,Z7593,(R u1 Z201 1)⟩,⟨Z1078,(R Z5401 u86 86),Z1078,Z1078⟩,⟨Z2168,(R Z6223 u82 82),Z2168,Z2168⟩,⟨Z2997,(R (R Z6903 u82 82) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z406,Z4766,Z7812,Z406⟩,⟨(R Z1362 u19 19),(R (R Z5656 u32 32) u96 96),(R Z1362 u19 19),(R Z1362 u19 19)⟩,⟨(R u38 Z2357 38),Z6450,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3165 127),Z7024,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5963 u82 82),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2543 49),Z6598,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z7167,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,Z7458,(R u1 Z39 1)⟩,⟨Z875,Z5297,Z875,Z875⟩,⟨(R u104 Z2006 104),Z6119,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2846 127),(R Z6803 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z251 38),Z3863,Z7648,(R u38 Z251 38)⟩,⟨(R u83 Z1174 83),(R (R Z5460 u32 32) u96 96),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨(R Z2214 u44 44),Z6319,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3037 63),Z6938,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,(R Z4813 u90 90),Z471,Z471⟩,⟨Z1398,(R (R Z5730 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2387,Z6483,Z2387,Z2387⟩,⟨(R u118 Z3217 118),(R Z7052 u82 82),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z694,(R (R Z5078 u86 86) u100 100),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5995,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6671,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,(R (R Z7206 u82 82) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z7514 u88 88),(R u1 Z92 1)⟩,⟨(R u83 (R Z966 u81 81) 83),(R (R Z5335 u86 86) u90 90),(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨Z2084,Z6155,Z2084,Z2084⟩,⟨(R u104 Z2891 104),Z6838,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4148 u32 32) u96 96),Z7696,(R (R Z299 u86 86) u102 102)⟩,⟨Z1235,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1235,Z1235⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6366 u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R Z3094 u44 44),Z6961,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4904 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1447,(R Z5761 u100 100),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6531,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z7101,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z714,(R (R Z5142 u32 32) u96 96),Z714,Z714⟩,⟨Z1774,Z6028,Z1774,Z1774⟩,⟨Z2667,Z6720,Z2667,Z2667⟩,⟨Z3467,(R Z7234 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z160,Z3761,(R Z7543 u88 88),Z160⟩,⟨(R u83 Z1006 83),(R (R (R Z5372 u32 32) u86 86) u96 96),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2136,(R Z6192 u82 82),Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z6873,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,(R (R Z4540 u32 32) u96 96),Z7744,Z349⟩,⟨Z1294,(R Z5577 u90 90),Z1294,Z1294⟩,⟨Z2338,Z6410,Z2338,Z2338⟩,⟨(R u108 Z3114 108),Z6986,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z586,(R (R Z4951 u76 76) u86 86),Z586,Z586⟩,⟨Z1496,Z5828,Z1496,Z1496⟩,⟨(R u49 Z2516 49),Z6560,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3267 63),Z7124,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5202 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,Z6056,Z1821,Z1821⟩,⟨(R Z2697 u100 100),Z6740,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3547,(R Z7257 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7408 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R (R Z5265 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),Z6092,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z6783,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,Z7622,(R u65 Z221 65)⟩,⟨Z1084,(R Z5408 u86 86),Z1084,Z1084⟩,⟨(R u108 Z2174 108),(R Z6232 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3008,(R Z6907 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),(R Z4774 u100 100),Z7841,(R u1 Z426 1)⟩,⟨Z1370,(R (R Z5662 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u38 Z2362 38),Z6456,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3196,Z7035,Z3196,Z3196⟩⟩,⟨⟨Z669,(R (R Z5014 u76 76) u100 100),Z669,Z669⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5975 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),Z6615,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,(R Z7189 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R Z7498 u88 88),(R u1 Z43 1)⟩,⟨Z888,Z5311,Z888,Z888⟩,⟨(R u104 Z2013 104),Z6128,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2852 127),Z6818,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z261,Z3874,Z7657,Z261⟩,⟨Z1186,(R Z5472 u100 100),Z1186,Z1186⟩,⟨(R u108 Z2223 108),Z6336,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3051 127),Z6945,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z481,(R (R Z4827 u32 32) u96 96),Z481,Z481⟩,⟨Z1408,(R (R Z5735 u32 32) u96 96),Z1408,Z1408⟩,⟨(R Z2396 u102 102),Z6495,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3222,(R Z7083 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z702,(R Z5102 u90 90),Z702,Z702⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6692,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,(R (R Z7214 u82 82) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R Z7522 u88 88),(R u65 Z116 65)⟩,⟨Z981,(R (R (R Z5341 u32 32) u86 86) u96 96),Z981,Z981⟩,⟨Z2107,Z6160,Z2107,Z2107⟩,⟨Z2912,Z6844,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4269 u32 32) u86 86) u96 96),Z7711,(R u15 Z315 15)⟩,⟨Z1273,(R (R Z5543 u90 90) u100 100),Z1273,Z1273⟩,⟨Z2295,(R Z6372 u88 88),Z2295,Z2295⟩,⟨Z3099,Z6970,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4921 u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,(R Z5770 u100 100),Z1478,Z1478⟩,⟨(R Z2477 u44 44),Z6536,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),Z7107,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,(R (R Z5146 u32 32) u96 96),Z718,Z718⟩,⟨Z1786,(R Z6034 u82 82),Z1786,Z1786⟩,⟨Z2671,Z6725,Z2671,Z2671⟩,⟨Z3493,(R Z7239 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z165,Z3765,(R Z7556 u88 88),Z165⟩,⟨Z1025,(R (R Z5378 u86 86) u100 100),Z1025,Z1025⟩,⟨Z2144,(R Z6198 u82 82),Z2144,Z2144⟩,⟨Z2978,(R Z6884 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4548 u32 32) u96 96),Z7758,(R Z376 u40 40)⟩,⟨Z1298,(R (R Z5600 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2342,Z6416,Z2342,Z2342⟩,⟨Z3119,Z6992,Z3119,Z3119⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4972 u76 76) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1505,Z5850,Z1505,Z1505⟩,⟨(R u113 Z2525 113),Z6570,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z7129,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5222 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6062,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6749 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3557,(R Z7266 u82 82),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,Z7424,(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R Z5273 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1933 38),(R Z6102 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2814 63),Z6792,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,Z7633,(R u65 Z232 65)⟩,⟨Z1093,(R Z5414 u86 86),Z1093,Z1093⟩,⟨(R u108 Z2178 108),Z6302,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3015 u90 90),(R Z6913 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4788 u32 32) u86 86) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1377,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1377,Z1377⟩,⟨(R u38 Z2366 38),Z6463,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3201 u54 54),(R Z7041 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z682,(R Z5052 u76 76),Z682,Z682⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5982,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6627,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,(R Z7193 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R Z7503 u88 88),(R u65 Z63 65)⟩,⟨(R u83 Z950 83),(R Z5323 u86 86),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨(R u104 Z2066 104),Z6134,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2877,Z6825,Z2877,Z2877⟩⟩,⟨⟨Z268,Z3880,Z7677,Z268⟩,⟨Z1194,(R Z5518 u90 90),Z1194,Z1194⟩,⟨Z2231,(R Z6350 u88 88),Z2231,Z2231⟩,⟨(R u127 Z3062 127),(R Z6949 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z485,(R (R Z4855 u32 32) u96 96),Z485,Z485⟩,⟨(R Z1420 u32 32),(R (R Z5741 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2401,Z6500,Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z7087 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z706,(R Z5111 u90 90),Z706,Z706⟩,⟨(R (R Z1759 u100 100) u102 102),Z6014,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 (R u83 Z2636 83) 113),Z6706,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3439,(R Z7218 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R Z7528 u88 88),(R u65 Z127 65)⟩,⟨Z985,(R (R (R (R Z5363 u32 32) u86 86) u96 96) u100 100),Z985,Z985⟩,⟨Z2115,(R (R Z6178 u82 82) u88 88),Z2115,Z2115⟩,⟨(R u113 Z2940 113),Z6852,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4380 u32 32) u90 90) u96 96),Z7727,(R u79 Z331 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5547 u90 90) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2304,(R Z6388 u88 88),Z2304,Z2304⟩,⟨Z3106,Z6974,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z551 79),(R Z4930 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,(R Z5775 u100 100),Z1482,Z1482⟩,⟨(R u104 Z2495 104),Z6546,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3257 127),Z7112,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z722,(R Z5156 u100 100),Z722,Z722⟩,⟨Z1791,Z6043,Z1791,Z1791⟩,⟨Z2680,(R Z6731 u82 82),Z2680,Z2680⟩,⟨Z3521,(R Z7245 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z179,Z3774,Z7567,Z179⟩,⟨Z1063,(R Z5390 u86 86),Z1063,Z1063⟩,⟨Z2154,(R Z6203 u82 82),Z2154,Z2154⟩,⟨Z2986,Z6890,Z2986,Z2986⟩⟩,⟨⟨Z380,(R (R Z4735 u76 76) u86 86),Z7772,Z380⟩,⟨Z1302,(R (R Z5605 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2347,Z6428,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z7000,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4981 u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,Z5954,Z1509,Z1509⟩,⟨(R u113 Z2530 113),Z6579,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),Z7136,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5227 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1874 38),Z6067,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2738 113),(R Z6753 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R Z7279 u82 82),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R Z7291 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z752 79),(R (R Z5247 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1891,Z6079,Z1891,Z1891⟩,⟨(R u118 Z2781 118),(R Z6760 u82 82),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3800,Z7580,(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5396 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u108 Z2165 108),(R Z6219 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2991,Z6898,Z2991,Z2991⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4757 u32 32) u96 96),Z7804,(R u104 Z394 104)⟩,⟨Z1307,Z5640,Z1307,Z1307⟩,⟨(R u38 Z2353 38),Z6440,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3162 127),Z7012,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,Z5959,Z1520,Z1520⟩,⟨(R u113 Z2537 113),Z6590,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7151,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,Z7441,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5292,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),Z6112,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6797 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3860,Z7643,Z244⟩,⟨(R Z1155 u19 19),(R (R (R Z5454 u32 32) u96 96) u100 100),(R Z1155 u19 19),(R Z1155 u19 19)⟩,⟨Z2187,Z6314,Z2187,Z2187⟩,⟨(R u63 Z3023 63),Z6935,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4797 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R (R Z5725 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2381,Z6479,Z2381,Z2381⟩,⟨(R u118 Z3212 118),(R Z7047 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z691,(R (R Z5062 u32 32) u96 96),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5991,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),Z6663,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,(R (R Z7203 u82 82) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R Z7511 u88 88),Z88⟩,⟨(R u83 Z963 83),(R (R Z5332 u86 86) u90 90),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6140,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2885 u40 40) u54 54),Z6833,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3886,Z7691,(R (R Z296 u86 86) u102 102)⟩,⟨Z1205,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1205,Z1205⟩,⟨(R u108 Z2280 108),(R Z6362 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3082,(R Z6956 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4864 u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5749 u32 32) u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6520,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),Z7096,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z711,(R (R (R Z5138 u32 32) u96 96) u100 100),Z711,Z711⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨Z2664,Z6716,Z2664,Z2664⟩,⟨Z3462,(R Z7228 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z150,Z3758,(R Z7538 u88 88),Z150⟩,⟨Z990,(R (R (R Z5369 u32 32) u86 86) u96 96),Z990,Z990⟩,⟨Z2133,(R Z6187 u82 82),Z2133,Z2133⟩,⟨(R u113 Z2953 113),Z6862,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4528 u32 32) u96 96),Z7737,(R u79 Z343 79)⟩,⟨Z1291,(R Z5568 u90 90),Z1291,Z1291⟩,⟨Z2327,Z6402,Z2327,Z2327⟩,⟨(R u108 Z3111 108),Z6982,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z567,(R (R (R Z4942 u76 76) u86 86) u100 100),Z567,Z567⟩,⟨Z1493,Z5818,Z1493,Z1493⟩,⟨(R u49 Z2511 49),Z6556,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z7119,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5197 u32 32) u86 86) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1814 u100 100),Z6051,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2694 u100 100),Z6737,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3536,(R Z7253 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7401 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R (R Z5261 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z6088,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z6780,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u1 Z206 1),Z3828,Z7596,(R u1 Z206 1)⟩,⟨Z1079,(R Z5402 u86 86),Z1079,Z1079⟩,⟨Z2169,(R Z6224 u82 82),Z2169,Z2169⟩,⟨Z3002,(R Z6904 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z411 1),(R Z4768 u86 86),Z7816,(R u1 Z411 1)⟩,⟨Z1364,(R (R Z5659 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2358,Z6452,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z7026,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5964 u82 82),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6599,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7169,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R Z7489 u88 88),(R u1 Z40 1)⟩,⟨Z885,Z5304,Z885,Z885⟩,⟨(R u104 Z2007 104),Z6120,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2847 127),(R Z6805 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z255,Z3866,Z7649,Z255⟩,⟨(R Z1179 u88 88),(R (R Z5461 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2217 108),Z6320,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3045 127),Z6940,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R (R (R Z4815 u32 32) u90 90) u96 96),Z472,Z472⟩,⟨Z1402,(R (R Z5732 u32 32) u96 96),Z1402,Z1402⟩,⟨Z2390,Z6490,Z2390,Z2390⟩,⟨(R u118 Z3218 118),(R Z7068 u88 88),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z695,(R Z5081 u86 86),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5996,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6672,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R (R Z7207 u82 82) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z7518 u88 88),(R u1 Z101 1)⟩,⟨(R u83 (R Z967 u81 81) 83),(R (R Z5336 u86 86) u90 90),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨Z2096,Z6156,Z2096,Z2096⟩,⟨(R u118 Z2896 118),Z6839,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z300,(R (R Z4212 u32 32) u96 96),Z7701,Z300⟩,⟨Z1236,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1236,Z1236⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6367 u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R Z3095 u44 44),Z6963,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z512,(R (R Z4905 u76 76) u86 86),Z512,Z512⟩,⟨Z1452,(R Z5762 u100 100),Z1452,Z1452⟩,⟨Z2454,Z6532,Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z7103,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,(R (R Z5143 u32 32) u96 96),Z715,Z715⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨Z2668,Z6721,Z2668,Z2668⟩,⟨Z3488,(R Z7235 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,Z3762,(R Z7545 u88 88),Z161⟩,⟨Z1016,(R (R Z5374 u86 86) u100 100),Z1016,Z1016⟩,⟨Z2141,(R Z6194 u82 82),Z2141,Z2141⟩,⟨Z2961,Z6878,Z2961,Z2961⟩⟩,⟨⟨Z353,(R (R Z4541 u32 32) u96 96),Z7745,Z353⟩,⟨Z1295,(R Z5580 u90 90),Z1295,Z1295⟩,⟨Z2339,Z6411,Z2339,Z2339⟩,⟨Z3115,Z6988,Z3115,Z3115⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1497,Z5831,Z1497,Z1497⟩,⟨(R u49 Z2517 49),Z6566,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3269 63),Z7125,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z5204 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1822,Z6058,Z1822,Z1822⟩,⟨(R Z2699 u100 100),Z6744,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3550,(R Z7259 u82 82),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7410 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R (R Z5266 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z6098,Z1923,Z1923⟩,⟨Z2806,Z6784,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),Z3832,Z7627,(R u65 Z225 65)⟩,⟨Z1087,(R Z5411 u86 86),Z1087,Z1087⟩,⟨(R u108 Z2175 108),(R Z6294 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3012,(R Z6908 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),Z4777,Z7850,(R u65 Z434 65)⟩,⟨Z1371,Z5683,Z1371,Z1371⟩,⟨(R u38 Z2363 38),Z6458,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3198 u54 54),(R Z7038 u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z671,(R Z5029 u76 76),Z671,Z671⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5976 u88 88),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6616,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z7190 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R Z7500 u88 88),(R u1 Z44 1)⟩,⟨Z889,Z5312,Z889,Z889⟩,⟨Z2029,Z6130,Z2029,Z2029⟩,⟨Z2855,Z6819,Z2855,Z2855⟩⟩,⟨⟨(R u38 Z262 38),Z3875,Z7659,(R u38 Z262 38)⟩,⟨Z1188,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1188,Z1188⟩,⟨(R u108 Z2224 108),Z6338,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3056 127),(R Z6946 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z482,(R (R Z4838 u32 32) u96 96),Z482,Z482⟩,⟨Z1409,(R (R Z5736 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2397,Z6496,Z2397,Z2397⟩,⟨(R u118 Z3223 118),(R Z7084 u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z703,(R (R (R Z5104 u32 32) u90 90) u96 96),Z703,Z703⟩,⟨(R u38 Z1723 38),Z6006,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 (R u83 Z2633 83) 113),Z6698,(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3434,(R Z7215 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3722,(R Z7523 u88 88),(R u83 (R u65 Z117 65) 83)⟩,⟨Z982,(R Z5346 u86 86),Z982,Z982⟩,⟨Z2108,Z6166,Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z6845,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4271 u32 32) u86 86) u96 96),Z7719,(R u15 Z318 15)⟩,⟨Z1274,(R (R Z5544 u90 90) u100 100),Z1274,Z1274⟩,⟨Z2300,(R Z6379 u88 88),Z2300,Z2300⟩,⟨(R u108 Z3100 108),Z6971,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4923 u76 76) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R Z5771 u100 100),Z1479,Z1479⟩,⟨(R Z2478 u40 40),Z6538,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),Z7108,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,(R (R Z5147 u32 32) u96 96),Z719,Z719⟩,⟨Z1787,(R Z6035 u82 82),Z1787,Z1787⟩,⟨Z2672,Z6727,Z2672,Z2672⟩,⟨Z3495,(R Z7240 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z166,Z3767,(R Z7561 u88 88),Z166⟩,⟨Z1044,(R (R Z5379 u86 86) u100 100),Z1044,Z1044⟩,⟨Z2145,(R Z6199 u82 82),Z2145,Z2145⟩,⟨Z2980,Z6886,Z2980,Z2980⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4552 u32 32) u96 96),Z7763,(R Z377 u40 40)⟩,⟨Z1299,(R (R Z5601 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2343,Z6418,Z2343,Z2343⟩,⟨Z3124,Z6993,Z3124,Z3124⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4975 u76 76) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1506,Z5856,Z1506,Z1506⟩,⟨(R u113 Z2526 113),Z6571,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),Z7131,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5223 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6063,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6750 u82 82) u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3559,(R Z7268 u82 82),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3645,Z7434,(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R Z5274 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1942 38),(R Z6103 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2815 63),(R Z6793 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z7634,(R u65 Z233 65)⟩,⟨(R Z1100 u54 54),(R Z5417 u86 86),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2179,Z6306,Z2179,Z2179⟩,⟨(R Z3016 u90 90),(R Z6914 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4789 u86 86) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u83 Z1381 83),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u38 Z2368 38),Z6464,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3203 u54 54),(R Z7042 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z683,(R Z5054 u76 76),Z683,Z683⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5983,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6657,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3392,(R Z7198 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R Z7504 u88 88),(R u65 Z65 65)⟩,⟨(R u83 Z951 83),(R (R Z5327 u86 86) u90 90),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨(R u104 Z2076 104),Z6135,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2880 u40 40) u54 54),Z6826,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z275,Z3881,Z7682,Z275⟩,⟨Z1195,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1195,Z1195⟩,⟨Z2241,(R Z6352 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z6950 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z492,(R (R Z4856 u32 32) u96 96),Z492,Z492⟩,⟨Z1429,(R (R Z5743 u32 32) u96 96),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6503,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7089 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z707,(R Z5112 u90 90),Z707,Z707⟩,⟨(R (R Z1760 u100 100) u102 102),Z6015,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2647,Z6707,Z2647,Z2647⟩,⟨Z3452,(R Z7221 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3738,(R Z7530 u88 88),(R u83 (R u65 Z128 65) 83)⟩,⟨Z986,(R (R (R Z5365 u32 32) u86 86) u96 96),Z986,Z986⟩,⟨Z2116,(R (R Z6179 u82 82) u88 88),Z2116,Z2116⟩,⟨(R u113 Z2943 113),Z6855,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4428 u32 32) u96 96),Z7729,(R u79 Z334 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5548 u90 90) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2312,(R Z6390 u88 88),Z2312,Z2312⟩,⟨(R u108 Z3107 108),Z6976,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4933 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1483,(R Z5779 u100 100),Z1483,Z1483⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6547,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3258 127),Z7114,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z723,Z5174,Z723,Z723⟩,⟨Z1808,(R Z6046 u88 88),Z1808,Z1808⟩,⟨Z2682,Z6733,Z2682,Z2682⟩,⟨Z3525,(R Z7247 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3793,Z7568,(R (R Z189 u76 76) u100 100)⟩,⟨Z1064,(R Z5391 u86 86),Z1064,Z1064⟩,⟨Z2155,(R Z6204 u82 82),Z2155,Z2155⟩,⟨Z2987,Z6891,Z2987,Z2987⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4737 u76 76) u90 90),Z7783,(R u104 Z383 104)⟩,⟨Z1303,(R (R Z5606 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2348,Z6434,Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z7001,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4988 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z5955,Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z6580,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),Z7141,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5228 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1875 38),Z6068,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2739 113),(R Z6754 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7280 u82 82),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37365 ok37365)
