import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s29822 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227987) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 131952335061104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436399685) (lf 105014769614890) (lf 5436399685) (lf 5436399685)) (node (lf 16846250187) (lf 882803388063301668) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 94568939282476) (lf 2885902347) (lf 2885902347)) (node (lf 59927477723173) (lf 756690507627036700) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223439) (lf 747672307484622856) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 8560118003799113007142) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724123619464) (lf 927848736896958504) (lf 79724123619464) (lf 79724123619464)) (node (lf 30239992635415) (lf 1008898683830009896) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 972854491231846412) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 108864805060676) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 100066497888310) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575901) (lf 8855446067257749012544) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 15838576660) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 9003074058645175894072) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 7084306408210998558736) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047159889) (lf 15570821224) (lf 7047159889) (lf 7047159889)) (node (lf 132507057873069) (lf 1098979471933243428) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887580933094851559428) (lf 878301992559493136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142112669538808283150) (lf 864776898684125212) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 103363220307976) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 11409162282) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 878304193461829676) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7600923344060025405484) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 108861046964236) (lf 53332555816989) (lf 53332555816989)) (node (lf 1827007) (lf 14093533264) (lf 1827007) (lf 1827007))) (node (node (lf 270351) (lf 102265521143866) (lf 270351) (lf 270351)) (node (lf 864795044787617948) (lf 117656066654294) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443580645) (lf 103359462211604) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 8707836083671761879100) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 7084369458605781860368) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772377291) (lf 1004418178912763974) (lf 15772377291) (lf 15772377291)) (node (lf 16175194287) (lf 1098989367538040868) (lf 16175194287) (lf 16175194287))) (node (node (lf 11611021453) (lf 107212048367632) (lf 11611021453) (lf 11611021453)) (node (lf 102816619585683) (lf 6862963506918730334248) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482309) (lf 8560117987306438590472) (lf 16443482309) (lf 16443482309)) (node (lf 113643749955258445950943320) (lf 8707755008982864412714) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14563942537) (lf 107213927448620) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 1008900882584829996) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 972854491232206860) (lf 778327) (lf 778327)) (node (lf 141303352131776) (lf 6936804531906789441586) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1237135) (lf 107215269593152) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705568800) (lf 122604673957896) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 801731996492808228) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 8560262136579375169606) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (node (lf 129204227498123) (lf 927820696397660176) (lf 129204227498123) (lf 129204227498123)) (node (lf 129755929673868) (lf 76974940848136) (lf 129755929673868) (lf 129755929673868)) (node (lf 141303419347177) (lf 97867675353126) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706443) (lf 963877533110681628) (lf 13892706443) (lf 13892706443)) (node (lf 7852154917) (lf 8265006128515753967656) (lf 7852154917) (lf 7852154917)) (node (lf 135804116164807) (lf 972852292208951304) (lf 135804116164807) (lf 135804116164807)) (node (lf 1130536563082215610) (lf 108863999754296) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10537361555) (lf 837769597188259894) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 864793391090106426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909216) (lf 127550328438804) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375377) (lf 7305757431078695960632) (lf 3375377) (lf 3375377))) (node (node (lf 15100813469) (lf 1080981569252753494) (lf 15100813469) (lf 15100813469)) (node (lf 1663171) (lf 129755190755348) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461608) (lf 1044928579017981988) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 10939760760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352519) (lf 14966784056) (lf 5973352519) (lf 5973352519)) (node (lf 1941613) (lf 990889780730806308) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 123156241842243) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 8043555121041219354652) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412305) (lf 828737101985251336) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 8560136018197622521894) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 1080956280485314600) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 8264925065921484406828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 6789149493632830849036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 127556503011396) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186381) (lf 927843788759089210) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 105561438748736) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 891810587452260372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 891816085681651772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 8855193839290336739344) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532535098593296452) (lf 16376389748) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16175177901) (lf 990895278289027108) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652997286160605188) (lf 878307490117713936) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384971431) (lf 8265105201110486532124) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953375891) (lf 9127460872) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 127554758180906) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237127) (lf 927848737165393964) (lf 1237127) (lf 1237127)) (node (lf 35737953558569) (lf 864785694508711980) (lf 35737953558569) (lf 35737953558569)) (node (lf 1567305453124927516) (lf 120955675049996) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067569) (lf 15838576720) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 963875884313002048) (lf 188431) (lf 188431)) (node (lf 516155) (lf 119855089909850) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 1098986069003108372) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 891820483728162884) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468488) (lf 819734305340571664) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832722117) (lf 1004418179181199434) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 134148203872292) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611119757) (lf 878294296783290396) (lf 11611119757) (lf 11611119757)) (node (lf 1089973376620322978) (lf 8043555127638289121320) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134154915823812) (lf 846751502105542664) (lf 134154915823812) (lf 134154915823812)) (node (lf 113643749955258445145505848) (lf 101167015591986) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118757994446984) (lf 864786796906020910) (lf 118757994446984) (lf 118757994446984)) (node (lf 94905178124558541550665770) (lf 94566322470956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 8707836057283482812428) (lf 1827031) (lf 1827031)) (node (lf 3252619) (lf 9002839868166017318962) (lf 3252619) (lf 3252619))) (node (node (lf 1826959) (lf 963883583041880142) (lf 1826959) (lf 1826959)) (node (lf 869299194305118368) (lf 105012756348940) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870068535266164902) (lf 91264834125860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522875) (lf 1044956066809086032) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2751602697) (lf 3391869) (lf 2751602697) (lf 2751602697)) (node (lf 8633913991695816810658) (lf 8855446040869469945872) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1695823) (lf 74769206771720) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 11140726822) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7600842263877932630150) (lf 1080953531236483100) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236857) (lf 8265069178910537269288) (lf 7852236857) (lf 7852236857)) (node (lf 9076798002144061571222) (lf 76968230027276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329235005) (lf 120958627840056) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 927841589735833654) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1008908579434659898) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 11408850964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 8560172056890246201400) (lf 3522833) (lf 3522833))) (node (node (lf 12953329809) (lf 1008926174237950042) (lf 12953329809) (lf 12953329809)) (node (lf 1876165) (lf 122607492284452) (lf 1876165) (lf 1876165)) (node (lf 131957033566376) (lf 13153894436) (lf 131957033566376) (lf 131957033566376)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 7084252365015470014480) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973270537) (lf 14966882372) (lf 5973270537) (lf 5973270537)) (node (lf 68727060930605) (lf 891813885987192868) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 734172510832263184) (lf 11476885643) (lf 11476885643)) (node (lf 103365704237196) (lf 774704906136551452) (lf 103365704237196) (lf 103365704237196)) (node (lf 7583965201) (lf 91268592222216) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 8560280133385698639910) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 92367030345768) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 8264961094718503436332) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 7231889365801174908940) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056439) (lf 118760544075846) (lf 2056439) (lf 2056439))) (node (node (lf 846764701413228684) (lf 981886984287633466) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570745373) (lf 1008919574282502222) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 1098976173398310932) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 8707773033276978577468) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 7600833256674315042832) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1004411580500721714) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 1098986069003108388) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049483) (lf 963877532305375248) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 8855446047466539712540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564352197) (lf 127552476479496) (lf 14564352197) (lf 14564352197)) (node (lf 16577781975) (lf 6936804527508742930474) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 981891932693938220) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 927836089560449068) (lf 8120705081) (lf 8120705081)) (node (lf 1810651) (lf 7305739392490930634764) (lf 1810651) (lf 1810651)) (node (lf 8658034785) (lf 129756868477016) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 1008911876090232867) (lf 1319063) (lf 1319063)) (node (lf 1564859) (lf 122604673466376) (lf 1564859) (lf 1564859)) (node (lf 7986798663) (lf 120952453726228) (lf 7986798663) (lf 7986798663)) (node (lf 3522863) (lf 972885277557784644) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 32438747488267) (lf 8265006115321614434320) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832722061) (lf 122610042732624) (lf 14832722061) (lf 14832722061)) (node (lf 62129856946281) (lf 1044953867785797668) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 819744752848519196) (lf 3154255887) (lf 3154255887)) (node (lf 4094107699) (lf 774711503206318120) (lf 4094107699) (lf 4094107699)) (node (lf 65426915254343) (lf 9002857859474782650376) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615707) (lf 11946033202) (lf 8389615707) (lf 8389615707))) (node (node (lf 118759605141640) (lf 981880387217866798) (lf 118759605141640) (lf 118759605141640)) (node (lf 103916399648923) (lf 8265006136212335362102) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537232) (lf 294932) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3318163) (lf 9002893911361545863218) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 1080977171206242382) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119008) (lf 1826836) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098345) (lf 1062940778772611108) (lf 8121098345) (lf 8121098345)) (lf 3440961))) (node (node (node (lf 9731907717) (lf 3539325) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 1080943083728535568) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 828737101985120264) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 134151559610406) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389073414974177288) (lf 89620667662364) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4093943829) (lf 8855401018067335692328) (lf 4093943829) (lf 4093943829)) (node (lf 6510288983) (lf 747674506507878412) (lf 6510288983) (lf 6510288983)) (node (lf 114852675792889672658288700) (lf 107764756545596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 981884785264377910) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 927847084408291392) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 13153894420) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 8560199078488010473528) (lf 3293461) (lf 3293461))) (node (node (lf 303139) (lf 119859854639194) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 122610042732580) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 14093533220) (lf 7315742763) (lf 7315742763)) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 702640714760290320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436383241) (lf 14966997074) (lf 5436383241) (lf 5436383241)) (node (lf 13429788193594314407980) (lf 972878680487821348) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1155085) (lf 774708755769425936) (lf 1155085) (lf 1155085)) (node (lf 129754989961356) (lf 837755300651417628) (lf 129754989961356) (lf 129754989961356)) (node (lf 12470512451469747699730) (lf 6936741458422261956616) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389566565) (lf 101166478721066) (lf 8389566565) (lf 8389566565))) (node (node (lf 945853788618670227) (lf 783720904101576748) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 7010591510958326464662) (lf 7084387488397454164012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 97865930522636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 134153707094086) (lf 2023663) (lf 2023663))) (node (node (lf 990895282651873420) (lf 1080966176089964602) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557073053) (lf 981902374564741206) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564549) (lf 101160438923284) (lf 7852564549) (lf 7852564549)) (node (lf 3424553) (lf 1062952873400860732) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378424328) (lf 774698308798349328) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12175328519691862294538) (lf 1099000916973879352) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 1062958370958917668) (lf 7449731119) (lf 7449731119))) (node (node (lf 95117487743109) (lf 1008913528579162128) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 1080949680798302236) (lf 1466419) (lf 1466419)) (node (lf 16443400389) (lf 801715505831755784) (lf 16443400389) (lf 16443400389)) (node (lf 66528306077785) (lf 8560136020396645777450) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416376969) (lf 1080971124496269356) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 8265123224305089069100) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 7969840193544191967244) (lf 15101304989) (lf 15101304989)) (node (lf 8657838145) (lf 134155183489116) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 1080969474624847936) (lf 1269911) (lf 1269911)) (node (lf 11806208975238779568160) (lf 14966390792) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577798375) (lf 1098997064119549972) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 9003056050843736145988) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 102816082665643) (lf 8043708236831480463376) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906414733) (lf 1099000918718709842) (lf 15906414733) (lf 15906414733)) (node (lf 13577380161132323242064) (lf 1098999263142838308) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956871) (lf 878307490923020316) (lf 9731956871) (lf 9731956871)) (node (lf 4094058533) (lf 8855256902879259574312) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038939215052822) (lf 8560172030501967134728) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 129754318340146) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 95668451344430) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 8265105215404137693238) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564942040) (lf 108856349065236) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178765) (lf 8560262125584258891826) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 113260637421646) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 105015977410580) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 846770192460890148) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3547567))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 8043537106642709839900) (lf 33538124898317) (lf 33538124898317)) (node (lf 999912930287337614) (lf 945830694041583624) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 7305739406784581795878) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724190736521) (lf 819747502097350696) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716799950966112292) (lf 981877085797302312) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 15101272279) (lf 846753699786424332) (lf 15101272279) (lf 15101272279)) (node (lf 1056891) (lf 120958896275516) (lf 1056891) (lf 1056891))) (node (node (lf 51129505521685) (lf 1080963977066709046) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064438813) (lf 963875881427320896) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892547) (lf 14093533204) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 8560280143281303289912) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 123156242038880) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 1004411579695415334) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726091) (lf 15838576676) (lf 15906726091) (lf 15906726091)) (lf 3457359))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 131954482544752) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 122606955659306) (lf 5973270597) (lf 5973270597)) (node (lf 16846250155) (lf 891810587452260388) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 102265520676922) (lf 5033517067) (lf 5033517067)) (node (lf 59926403915789) (lf 6420241642551826022428) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 765686706262540296) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 8707691956389057855526) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170764) (lf 981877088682983464) (lf 87970662170764) (lf 87970662170764)) (node (lf 65424633258023) (lf 1080956277599633448) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 1044912086343516172) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 13153992772) (lf 974959) (lf 974959))) (node (node (lf 85835946946058649289785356) (lf 107214598537270) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389140541) (lf 1008911877701107776) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 16375513108) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 7305793462074738245692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 7600815242275805528080) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973352457) (lf 15571083368) (lf 5973352457) (lf 5973352457)) (node (lf 15906726061) (lf 891816085010481188) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652990688889487364) (lf 837759150552727568) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 8265069172313467502620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 107761266884616) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 115460130095146) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 864785697394393132) (lf 3691175955) (lf 3691175955)) (node (lf 4362543159) (lf 7896071249239915102252) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 9395896332) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 14496235600) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 107214866972730) (lf 221207) (lf 221207)) (node (lf 103916332482716) (lf 8855446081551400173658) (lf 103916332482716) (lf 103916332482716)) (node (lf 15638241477) (lf 972880879511109652) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 8560280145480326545468) (lf 3309867) (lf 3309867)))) (node (node (node (lf 107761535877253) (lf 3441009) (lf 107761535877253) (lf 107761535877253)) (node (lf 101166412513416) (lf 7600878292670588829712) (lf 101166412513416) (lf 101166412513416)) (node (lf 14698504331) (lf 1004421477447696454) (lf 14698504331) (lf 14698504331)) (node (lf 16040943823) (lf 115454224498724) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049477) (lf 89619862355984) (lf 95118293049477) (lf 95118293049477)) (node (lf 133603213631667) (lf 7084324435803647606824) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269854691524) (lf 9002839845076273135624) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 113643749955258445950943288) (lf 972870983906623530) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14564139169) (lf 819750800632234030) (lf 14564139169) (lf 14564139169)) (node (lf 33539064487979) (lf 1008900882853265452) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 990868890010124300) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 828760193340211250) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 105564056027200) (lf 1564823) (lf 1564823)) (node (lf 106115557171361) (lf 1004418174752014344) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781959) (lf 828753594659684388) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 8707854103567829532742) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 102816082649227) (lf 963849493416689680) (lf 102816082649227) (lf 102816082649227)) (node (lf 129757137682572) (lf 6936606350433440595976) (lf 129757137682572) (lf 129757137682572)) (node (lf 1153054011731837160) (lf 101166210285606) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 981874339434151964) (lf 11745222791) (lf 11745222791)) (node (lf 7852154901) (lf 8855301938875533361192) (lf 7852154901) (lf 7852154901)) (node (lf 118211661586583) (lf 1044909887320621064) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019293) (lf 111063023042616) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537361547) (lf 878304194132918326) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 864793391358541882) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 134148203511828) (lf 876645) (lf 876645)) (node (lf 3408145) (lf 846777890384609336) (lf 3408145) (lf 3408145))) (node (node (lf 1319057) (lf 117658683899990) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 134155384815636) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 11945787428) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 13087244408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047094343) (lf 12819333180) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930667) (lf 1044932977064558628) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 131952334995523) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884139) (lf 8264916049926136627228) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434513) (lf 846751500763168776) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 9002857875967457067046) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 1080971124227833896) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 8855220876281263800364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 8560036924712169029644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 129755526299716) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730843) (lf 927848738104918074) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094009373) (lf 8265105228598277226574) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 97861903990804) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 8560181066288524214332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 756683910288834576) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532530699875680264) (lf 860288695843356722) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 15906676909) (lf 1044938474622779428) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321394720907) (lf 927831143100301328) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 963856090218020892) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 115457848393736) (lf 133605092909203) (lf 133605092909203)) (node (lf 113038991888536552793096246) (lf 129753781469226) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1499287) (lf 963864889196724268) (lf 1499287) (lf 1499287)) (node (lf 66524816023607) (lf 864785694777147436) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287716380) (lf 127552744914956) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067553) (lf 16375513168) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 963877535526600768) (lf 778263) (lf 778263)) (node (lf 516151) (lf 1080987063925211232) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 972886377069330452) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 7969885260326791331908) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3539313) (lf 4764852231) (lf 4764852231)) (node (lf 127555698237576) (lf 837748703850086416) (lf 127555698237576) (lf 127555698237576)) (node (lf 15906463941) (lf 1004421477716131914) (lf 15906463941) (lf 15906463941)) (node (lf 16040714415) (lf 972892974139195428) (lf 16040714415) (lf 16040714415))) (node (node (lf 6346382602072256233604) (lf 774708756574732316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1089971177395601554) (lf 8264916056523206393896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134155184259268) (lf 7969840191345168711688) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643749955257345633878072) (lf 103366038880306) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118759605141654) (lf 878307492130979886) (lf 118759605141654) (lf 118759605141654)) (node (lf 94905178124558541550665754) (lf 8265006131814288850990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 8560280119092047478796) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 846774591849726002) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627507527822) (lf 981897979403911246) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151800) (lf 14965571604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 972868784883023908) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1099005860212703312) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 1008885489422041104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523139655) (lf 765686706262409224) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663525096) (lf 118758396592166) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1187857) (lf 1080971123422527516) (lf 1187857) (lf 1187857)) (node (lf 3825508373) (lf 8855364989270316662824) (lf 3825508373) (lf 3825508373)) (node (lf 9076798002144061472918) (lf 9395404812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 127555697705016) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 927848737836482614) (lf 14698111123) (lf 14698111123)) (node (lf 4362575931) (lf 102262903865402) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 11945787412) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 8117459206319666413624) (lf 3178773) (lf 3178773))) (node (node (lf 15100813457) (lf 1008926176385433690) (lf 15100813457) (lf 15100813457)) (node (lf 1613957) (lf 122608700391460) (lf 1613957) (lf 1613957)) (node (lf 1925227) (lf 13288128548) (lf 1925227) (lf 1925227)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 8043483056850111528976) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047012361) (lf 13289119814) (lf 7047012361) (lf 7047012361)) (node (lf 68726792429613) (lf 909828284765110308) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624369291) (lf 878287698908119056) (lf 13624369291) (lf 13624369291)) (node (lf 129754989961386) (lf 783712105122873372) (lf 129754989961386) (lf 129754989961386)) (node (lf 62128917192721) (lf 6789149491433807593480) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131123) (lf 8707908129171172032550) (lf 8121131123) (lf 8121131123))) (node (node (lf 12013756563) (lf 107213658980392) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 8855256905078282829868) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 7305676342096147333132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 120959567364166) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084556) (lf 981891933633462330) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557187757) (lf 1008919574550937678) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852630117) (lf 846777889042399252) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 972880879511273532) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 7895981161854204739600) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033081278475) (lf 1004421476105519154) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 909835981346619428) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537246859) (lf 981874338628845584) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260750) (lf 1008892086491807772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443449555) (lf 129751499767816) (lf 16443449555) (lf 16443449555)) (node (lf 16577781943) (lf 9002839863767970807850) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 12282159239) (lf 12282159239)) (node (lf 8120639529) (lf 8265105209906579554348) (lf 8120639529) (lf 8120639529)) (node (lf 14832853149) (lf 8560117989505461846028) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 134154915053656) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 1008911880586788928) (lf 1319055) (lf 1319055)) (node (lf 1564855) (lf 122604673597448) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 134148203872276) (lf 7986798631) (lf 7986798631)) (node (lf 3375413) (lf 1044942872669454404) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3309943) (lf 9597689991) (lf 9597689991)) (node (lf 58827831894059) (lf 8855301925681393827856) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906463885) (lf 120959097602128) (lf 15906463885) (lf 15906463885)) (node (lf 62129722695761) (lf 1062968266563715108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 5301739535) (lf 5301739535)) (node (lf 3825623077) (lf 783718702192640040) (lf 3825623077) (lf 3825623077)) (node (lf 65426781003799) (lf 7305793433487435923464) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615675) (lf 118759201898546) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1008901984982138926) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 864791192066850870) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095537184) (lf 97859890610196) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 9002902918560800620594) (lf 3326211) (lf 3326211))) (node (node (lf 6509830173) (lf 1080977173353726030) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 105015306240020) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 1098969576328445988) (lf 66528037642281) (lf 66528037642281)) (lf 3473729))) (node (node (node (lf 11342520453) (lf 3359103) (lf 11342520453) (lf 11342520453)) (node (lf 33538124898341) (lf 79173159682064) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813078204559) (lf 846751500763037704) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896979) (lf 6936777503711955402790) (lf 7986896979) (lf 7986896979))) (node (node (lf 10035389081661512728588) (lf 107212853706780) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7852236837) (lf 963862687287787560) (lf 7852236837) (lf 7852236837)) (node (lf 66526963769431) (lf 9395535884) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672121417788) (lf 108864268189756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 981891933365026870) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124077) (lf 927847084676726848) (lf 4094124077) (lf 4094124077)) (node (lf 1876131) (lf 13288128532) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 9002920936257845018680) (lf 3326229) (lf 3326229))) (node (node (lf 319523) (lf 119857707188314) (lf 319523) (lf 319523)) (node (lf 127007486173319) (lf 134155384815652) (lf 127007486173319) (lf 127007486173319)) (node (lf 7181262891) (lf 14496235556) (lf 7181262891) (lf 7181262891)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 702640715028725776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047159877) (lf 14497079384) (lf 7047159877) (lf 7047159877)) (node (lf 13429788191944845590572) (lf 990893079265738788) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944059559947) (lf 878296495001272336) (lf 15944059559947) (lf 15944059559947)) (node (lf 1433647) (lf 837755300919853084) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 765686708812726280) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 103365502009386) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946329107) (lf 819749701120606252) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 8855274919476792344620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 101164465455116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 118760812511306) (lf 2023615) (lf 2023615))) (node (node (lf 990895282853224588) (lf 1080971125435793466) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 864795044787617948) (lf 8855446079352376918102) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7852564517) (lf 990893079265738772) (lf 7852564517) (lf 7852564517)) (node (lf 3457321) (lf 1098981670956695612) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 774698309066784784) (lf 101716168335497) (lf 101716168335497)) (node (lf 14698537163) (lf 1004411581708681284) (lf 14698537163) (lf 14698537163)) (node (lf 16175194347) (lf 1098987168514752548) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940485) (lf 1080953530431176720) (lf 9731940485) (lf 9731940485)) (node (lf 3959873587) (lf 85770229448732) (lf 3959873587) (lf 3959873587)) (node (lf 14832836805) (lf 7748434226463977652232) (lf 14832836805) (lf 14832836805)) (node (lf 66528306077753) (lf 8707709972986590625834) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14563860617) (lf 94568939716652) (lf 14563860617) (lf 14563860617)) (node (lf 12416639145) (lf 8855419034664868462636) (lf 12416639145) (lf 12416639145)) (node (lf 1810589) (lf 8560136003903971360780) (lf 1810589) (lf 1810589)) (node (lf 17248952545) (lf 129757942218856) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 1080971125838446656) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601592) (lf 1004400582565707784) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257863) (lf 1044956066809085972) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 972886377069412422) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 8265069165716397735952) (lf 96218878664843) (lf 96218878664843)) (node (lf 15906611341) (lf 630578715964833800) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323209296) (lf 1062977062656868388) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745239183) (lf 927831143905607708) (lf 11745239183) (lf 11745239183)) (node (lf 4094058517) (lf 819747499211669544) (lf 4094058517) (lf 4094058517)) (node (lf 119311441748167) (lf 891787498379329544) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 134152364916786) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644179) (lf 107214061633582) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 1008906380142968886) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714764448) (lf 111055640756244) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244301) (lf 9002983983354093436978) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 113262784905294) (lf 1319069) (lf 1319069)) (node (lf 680003) (lf 122608834625556) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 882798990016725028) (lf 132506789404841) (lf 132506789404841)) (lf 3178821))) (node (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723179) (lf 8264898035527627112476) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998050958) (lf 990866690986377224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111830139851395719213236274) (lf 7453313359374526644262) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88520417976457) (lf 878301994170105896) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966112276) (lf 981877086065737768) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1777879) (lf 882782497342259212) (lf 1777879) (lf 1777879)) (node (lf 1056887) (lf 127555966140476) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 1080971125167358006) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 963875881695756352) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 14496235540) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 9003002001051137835064) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 123158389522528) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 122606687223846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726059) (lf 16375513124) (lf 15906726059) (lf 15906726059)) (lf 3490127))))) (node (node (node (node (node (lf 155659) (lf 3293523) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 131952335093872) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047012421) (lf 12819251250) (lf 7047012421) (lf 7047012421)) (node (lf 15772246187) (lf 97861903990820) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 105564055560256) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723149) (lf 6715389547731715719196) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465169) (lf 9127100424) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 9002839861568947552294) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170760) (lf 1008898686447255592) (lf 87970662170760) (lf 87970662170760)) (node (lf 65424633258007) (lf 1080956277868068904) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626206978123) (lf 1098955282677268492) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138689183988937637950) (lf 118760409858116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 864793393975787578) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 1008911877969543232) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 846774590507466772) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 882808886426894396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 7895963147455695224848) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094281) (lf 15839256684) (lf 7047094281) (lf 7047094281)) (node (lf 16175177957) (lf 103359462211620) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652997286160605194) (lf 878304191582781456) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11142328850567594819598) (lf 8855364982673246896156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 108860778528776) (lf 14698569875) (lf 14698569875)) (node (lf 7986896951) (lf 118758665027626) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838921751) (lf 878307491996762156) (lf 5838921751) (lf 5838921751)) (node (lf 3825655849) (lf 8265006130714777223212) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057693) (lf 115458116829196) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 14764703824) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 927847087293972544) (lf 221199) (lf 221199)) (node (lf 105565801250972) (lf 1008926171352268890) (lf 105565801250972) (lf 105565801250972)) (node (lf 16443613413) (lf 990895278289027092) (lf 16443613413) (lf 16443613413)) (node (lf 3326251) (lf 9003002003250161090620) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 127555698237606) (lf 8264961079325340647440) (lf 127555698237606) (lf 127555698237606)) (node (lf 15772246155) (lf 111063492853834) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 118753162035236) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246853) (lf 107212048400400) (lf 10537246853) (lf 10537246853)) (node (lf 133603213598867) (lf 7600833269868454576168) (lf 133603213598867) (lf 133603213598867)) (node (lf 120960776290500) (lf 7231970428395444469768) (lf 120960776290500) (lf 120960776290500)) (node (lf 113643749955258445950812216) (lf 1062942977796210730) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14564139145) (lf 878301994572759086) (lf 14564139145) (lf 14564139145)) (node (lf 32439015923739) (lf 1080958476622889004) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 1062926485121794060) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 8117396152626348228658) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 107215269625920) (lf 1826967) (lf 1826967)) (node (lf 141300197728441) (lf 1004421473286946824) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 846767993437601828) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 9003056051943247773766) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 8265123208911926280208) (lf 129205167022219) (lf 129205167022219)) (node (lf 1062970471896088716) (lf 8117197971152999383048) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507124990184) (lf 103365233573926) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892706439) (lf 1008895937198424092) (lf 13892706439) (lf 13892706439)) (node (lf 4094107685) (lf 864783495485456424) (lf 4094107685) (lf 4094107685)) (node (lf 9076798002144061571270) (lf 8560262102494514708488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 12348686392) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 8855419042361449857082) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 11140382740) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 8560136028093227171896) (lf 3457297) (lf 3457297))) (node (node (lf 1581217) (lf 117660831383638) (lf 1581217) (lf 1581217)) (node (lf 1613893) (lf 1564708) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 12348489764) (lf 128108541542568) (lf 128108541542568)) (lf 3424585)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 6198808649475800924176) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436399625) (lf 12617244732) (lf 5436399625) (lf 5436399625)) (node (lf 68726792478765) (lf 1098976173398310948) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476787339) (lf 13087211555) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 8855211860285916020764) (lf 130303739125901) (lf 130303739125901)) (node (lf 7584096337) (lf 1044909887320260616) (lf 7584096337) (lf 7584096337)) (node (lf 16309182643) (lf 972868784883367974) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 92367030124579) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 7084369473998944649260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 93467883945996) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 134153572876356) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638221) (lf 963872585778118714) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107757) (lf 8265123242996786741326) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 972875381952888852) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 8707755018878469062716) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 756683910557270032) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532535098593296392) (lf 860290894866645042) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1080994218402152620) (lf 1098981670956531748) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95117487743115) (lf 927848735286345744) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 8855419025868775440412) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 118756383326216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 134151828045866) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 963877534184423468) (lf 1761431) (lf 1761431)) (node (lf 66524279136297) (lf 8265069181109560524844) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 129751768203276) (lf 15101305051) (lf 15101305051)) (node (lf 8658067521) (lf 134154512400466) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 981890282822516800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516143) (lf 1080987064193646688) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 1044943972181000212) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 8560181070686570725444) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3424627) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 7600923328666862616592) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 115461539381328) (lf 13624713357) (lf 13624713357)) (node (lf 8855513644349823500462) (lf 1098993765584617508) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 878296495806578716) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 8855211866882985787432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134155184308420) (lf 8117414143935113560072) (lf 134155184308420) (lf 134155184308420)) (node (lf 2056315) (lf 107764085456946) (lf 2056315) (lf 2056315))) (node (node (lf 118759605059720) (lf 927837191689322542) (lf 118759605059720) (lf 118759605059720)) (node (lf 94905178124558541550600218) (lf 864786794020339758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 8707908114877520871436) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 8117414167024857743410) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 1008919577168183374) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 105014769303572) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584161895) (lf 990883183660941348) (lf 7584161895) (lf 7584161895)) (node (lf 3375425) (lf 9003074085033454960744) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907719) (lf 3441021) (lf 9731907719) (lf 9731907719)) (node (lf 8633913990596238000266) (lf 1008885489690476560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465358) (lf 9126969352) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 120957419880486) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 89620667629596) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852204069) (lf 927833890268758056) (lf 7852204069) (lf 7852204069)) (node (lf 9076798001593970114710) (lf 76971182817292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 129754720993336) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 963870386754863158) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 8265069192104676802624) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 12348489748) (lf 1925349) (lf 1925349)) (node (lf 3227925) (lf 8707755016679445807160) (lf 3227925) (lf 3227925))) (node (node (lf 15101075617) (lf 1080983768276009050) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 122608834625572) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 13556596772) (lf 7449976939) (lf 7449976939)) (lf 3260747)))) (node (node (node (node (lf 1138823) (lf 3277149) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 8264843985735028801552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973352517) (lf 14966898758) (lf 5973352517) (lf 5973352517)) (node (lf 13429788193594314408036) (lf 101160438923300) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 756694357259911184) (lf 13624500363) (lf 13624500363)) (node (lf 129753983303820) (lf 7084387479601361141788) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728595) (lf 8560036922513145774088) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 9003056034351061729318) (lf 8389566579) (lf 8389566579))) (node (node (lf 14161240211) (lf 92369916493864) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 819749698234925100) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 765688907835981836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 127556637229126) (lf 2056415) (lf 2056415))) (node (node (lf 990895282853224602) (lf 1008908582051905594) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557187741) (lf 1080977168320561230) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 882806686598234132) (lf 7315693637) (lf 7315693637)) (node (lf 3375401) (lf 990895278289190972) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378440740) (lf 8264916043329066860560) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12175256455500754599946) (lf 1062954527366152242) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 945864778902454308) (lf 7584211023) (lf 7584211023))) (node (node (lf 11610988683) (lf 981891930814890000) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664227982) (lf 1008892086760243228) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832787653) (lf 134149546344456) (lf 14832787653) (lf 14832787653)) (node (lf 16577650871) (lf 846770193803214890) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 1008913530458210348) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023593) (lf 8855401020266358947884) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853149) (lf 9002839847275296391180) (lf 14832853149) (lf 14832853149)) (node (lf 8657969249) (lf 127558113624156) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 1008911876090257472) (lf 1564833) (lf 1564833)) (node (lf 1564847) (lf 1004393985495842824) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 990910671452045332) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 1098986069003206724) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 864770301345923088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906611397) (lf 129757338239056) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132323242088) (lf 1098997064119549988) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 5301985295) (lf 5301985295)) (node (lf 3825623061) (lf 7084369471799921393704) (lf 3825623061) (lf 3825623061)) (node (lf 103366625961301253300994070) (lf 882780299124572168) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255135803) (lf 120958225186866) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378259) (lf 1008913530592428078) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 864791192335286326) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095471648) (lf 101158828146708) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 1098976173398556722) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 113260637388878) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 122607492284436) (lf 565315) (lf 565315)) (node (lf 7584161833) (lf 11408850980) (lf 7584161833) (lf 7584161833)) (lf 3506497))) (node (node (node (lf 11342585993) (lf 3383707) (lf 11342585993) (lf 11342585993)) (node (lf 24741897609229) (lf 6346436651858344083484) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 909801896485748744) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896947) (lf 9002812839971183280166) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035389081661512728584) (lf 774711505823563816) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7852236821) (lf 8265123222106065813544) (lf 7852236821) (lf 7852236821)) (node (lf 8120901719) (lf 801717702841630732) (lf 8120901719) (lf 8120901719)) (node (lf 114852565098911132447113276) (lf 12617121852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 1008906383028650038) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 8265105220901695832128) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 13556596756) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 1098979471933440056) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 1080987066810892384) (lf 352291) (lf 352291)) (node (lf 127008023044231) (lf 12819152934) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 14764703780) (lf 16040960235) (lf 16040960235)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 6346436645261274316816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973254153) (lf 14967046232) (lf 5973254153) (lf 5973254153)) (node (lf 13429788193594314358828) (lf 1044936275599491108) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559941) (lf 783715955024183312) (lf 15944059559941) (lf 15944059559941)) (node (lf 25841409253391) (lf 8265006121918684200988) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 97865662087176) (lf 14698602707) (lf 14698602707)) (node (lf 16443654372) (lf 107763548586026) (lf 16443654372) (lf 16443654372))) (node (node (lf 1946329093) (lf 878301994438541356) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651826838) (lf 837764096744439852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 103363488743436) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 120959835799626) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 102265521111098) (lf 270363) (lf 270363)) (node (lf 105565801365676) (lf 1008923972597448790) (lf 105565801365676) (lf 105565801365676)) (node (lf 6778560549) (lf 1044936275599491092) (lf 6778560549) (lf 6778560549)) (node (lf 3522857) (lf 8117540273311982485564) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 7600842263873569800208) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772278987) (lf 1004421477313478724) (lf 15772278987) (lf 15772278987)) (node (lf 16175194343) (lf 111056043720740) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293082253) (lf 1080971122617221136) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959840787) (lf 6420241649148895789096) (lf 3959840787) (lf 3959840787)) (node (lf 16443482329) (lf 8707664918298619166728) (lf 16443482329) (lf 16443482329)) (node (lf 66528305946681) (lf 9002857878166480322602) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14564139159) (lf 107213927415852) (lf 14564139159) (lf 14564139159)) (node (lf 12953526441) (lf 981879285088993324) (lf 12953526441) (lf 12953526441)) (node (lf 794719) (lf 8707745985290935238668) (lf 794719) (lf 794719)) (node (lf 17248952513) (lf 134155988795496) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 105561169854499) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 1004410478170505224) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 1099005860212703252) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 1044943972181082182) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 8855364976076177129488) (lf 102815948431499) (lf 102815948431499)) (node (lf 129757137682628) (lf 630578717038575624) (lf 129757137682628) (lf 129757137682628)) (node (lf 13577380161132188991568) (lf 1099005860212703268) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13892722831) (lf 927848736091652124) (lf 13892722831) (lf 13892722831)) (node (lf 7852236851) (lf 8855274917277769089064) (lf 7852236851) (lf 7852236851)) (node (lf 135804250415303) (lf 7969885227341442498568) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 103366441533496) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644171) (lf 95668451377198) (lf 3959644171) (lf 3959644171)) (node (lf 138001260109979) (lf 1008906380411404342) (lf 138001260109979) (lf 138001260109979)) (node (lf 9445746397716005191840) (lf 5369004052) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293453) (lf 8560280139982768406578) (lf 3293453) (lf 3293453))) (node (node (lf 10805813393) (lf 1008923975214694486) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 14965932052) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 891806189405683748) (lf 132506789388457) (lf 132506789388457)) (lf 3227973))) (node (node (node (lf 5033271307) (lf 89619861889040) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 8855193845887406506012) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998018190) (lf 1062924286098046984) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 7969822193439333613606) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 837761900606865448) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 8855446054063609479208) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 891789696731217932) (lf 15101272279) (lf 15101272279)) (node (lf 1056879) (lf 129754989428796) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 100066497855542) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 8265123235300205346880) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 14764703764) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 8707908139066776682552) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 123156242071648) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 12819185706) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 828760191729549348) (lf 16040943819) (lf 16040943819)) (lf 3539279))))) (node (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 131954482577520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 14966734898) (lf 4765294601) (lf 4765294601)) (node (lf 9224444023324234301610) (lf 972875381952888868) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 113260637044803) (lf 10403029131) (lf 10403029131)) (node (lf 11068532865973856059404) (lf 7084324429206577840156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192783) (lf 801715503818375176) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 8117414160427787976742) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662154376) (lf 1008913530189774888) (lf 87970662154376) (lf 87970662154376)) (node (lf 65424633159703) (lf 92367299215400) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398212635) (lf 91268860657676) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 120959433146436) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 878307492936286266) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 1080969471739166784) (lf 68723839311917) (lf 68723839311917)) (node (lf 1597603) (lf 882803388063301652) (lf 1597603) (lf 1597603)) (node (lf 3195173) (lf 8560172059089269456956) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 8264898028930557345808) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047159817) (lf 16376127604) (lf 7047159817) (lf 7047159817)) (node (lf 132507057823917) (lf 972880879511109668) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652997285959254020) (lf 864780748316999696) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 927827293198991388) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 111059801817096) (lf 16309182611) (lf 16309182611)) (node (lf 7986798647) (lf 120957688315946) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237139) (lf 927836092177694764) (lf 1237139) (lf 1237139)) (node (lf 8120639543) (lf 8855301941074556616748) (lf 8120639543) (lf 8120639543)) (node (lf 1567320846489067610) (lf 118756651761676) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658067577) (lf 15570108496) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 927848738507571264) (lf 778267) (lf 778267)) (node (lf 532543) (lf 1080983765658763354) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 1098981670956531732) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 9003056046445689634876) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580040) (lf 819734305072136208) (lf 127554691580040) (lf 127554691580040)) (node (lf 8634058124478159274122) (lf 122609103142986) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 129749620490276) (lf 16040911055) (lf 16040911055))) (node (node (lf 11610988677) (lf 756694358065217564) (lf 11610988677) (lf 11610988677)) (node (lf 837769598262853778) (lf 7895981175048344272936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134155184308434) (lf 7305757404690416893960) (lf 134155184308434) (lf 134155184308434)) (node (lf 113643491687329514818043960) (lf 8707908131370195288106) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101165808402568) (lf 837765199141748782) (lf 101165808402568) (lf 101165808402568)) (node (lf 67623924949035) (lf 1080958476891324460) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 8117540246923703418892) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 8560118010396182773810) (lf 3227907) (lf 3227907))) (node (node (lf 1564815) (lf 963883580894396494) (lf 1564815) (lf 1564815)) (node (lf 141300197728417) (lf 12818939916) (lf 141300197728417) (lf 141300197728417)) (node (lf 15503777959) (lf 891803990382395428) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 1044953867785797712) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 981863891926204432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129757137633420) (lf 8559919828922833928200) (lf 129757137633420) (lf 129757137633420)) (node (lf 140753663541484) (lf 107763280150566) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892968591) (lf 1008913529384468508) (lf 13892968591) (lf 13892968591)) (node (lf 4094107669) (lf 864783495753891880) (lf 4094107669) (lf 4094107669)) (node (lf 8191327264458147414166) (lf 8707908112678497615880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 118759604551736) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 878307492667850806) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 981886981401952314) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 1044926379994693652) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 9002857885863061717048) (lf 3490065) (lf 3490065))) (node (node (lf 1843361) (lf 117660831416406) (lf 1843361) (lf 1843361)) (node (lf 1459221259480481796) (lf 1826852) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131957033582760) (lf 12616957988) (lf 131957033582760) (lf 131957033582760)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 6346382602065745772560) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047159879) (lf 13154902084) (lf 7047159879) (lf 7047159879)) (node (lf 68727060930661) (lf 846777889042399268) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 10939760707) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884109) (lf 774704905868115996) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223377) (lf 1098953083654012936) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 8560262118987189125158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 92369916461096) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 7600878308063751618604) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 6936741460621285212172) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 13288210502) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 963877535123947578) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107741) (lf 8855446074954330406990) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 1044932977064558612) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 9002902924058358759484) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 7084324422609508073488) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098593280008) (lf 1004410480989077554) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1957999) (lf 1062957271447273508) (lf 1957999) (lf 1957999))) (node (node (lf 9731940491) (lf 963859940119330832) (lf 9731940491) (lf 9731940491)) (node (lf 855780147877691534) (lf 981870488727535644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832836819) (lf 120955406614536) (lf 14832836819) (lf 14832836819)) (node (lf 16577880247) (lf 6936777505910978658346) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 981879287706239020) (lf 12282159251) (lf 12282159251)) (node (lf 4362543145) (lf 927836089292013612) (lf 4362543145) (lf 4362543145)) (node (lf 15101305051) (lf 134149814779916) (lf 15101305051) (lf 15101305051)) (node (lf 8658034801) (lf 127557845188696) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 981891934036115520) (lf 1319067) (lf 1319067)) (node (lf 1581247) (lf 123153624793184) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 1098987168514752532) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 9002902928456405270596) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 4764917767) (lf 4764917767)) (node (lf 32438747504683) (lf 8043645186436697161744) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906611403) (lf 122609640030288) (lf 15906611403) (lf 15906611403)) (node (lf 1974385) (lf 990910671452045348) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 783715955829489692) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 774711502937882664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 8560136001704948105224) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615731) (lf 111062620389426) (lf 8389615731) (lf 8389615731))) (node (node (lf 972878685320429704) (lf 963877534318641198) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 103916399648939) (lf 8265069182209072152622) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555800657) (lf 91262015537172) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293443) (lf 9002857882564526833714) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 1008919579315667022) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231151776) (lf 1564692) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584161893) (lf 1044926379994693668) (lf 7584161893) (lf 7584161893)) (lf 3408193))) (node (node (node (lf 11342520455) (lf 3506557) (lf 11342520455) (lf 11342520455)) (node (lf 8633913991695749628042) (lf 1080943083460100112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929432590) (lf 801715503818244104) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 127554489745446) (lf 7986913395) (lf 7986913395))) (node (node (lf 82209907356971112272592904) (lf 107212853674012) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7852204053) (lf 8265105207707556298792) (lf 7852204053) (lf 7852204053)) (node (lf 1777753) (lf 972854491231715340) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 134152767569976) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 963877534855512118) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 8855365002464456196160) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 12616957972) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 9002902921859335503928) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 1080983770423492698) (lf 1335331) (lf 1335331)) (node (lf 5839118407) (lf 122609640030244) (lf 5839118407) (lf 5839118407)) (node (lf 7315742795) (lf 655396) (lf 7315742795) (lf 7315742795)) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3293533) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447522) (lf 8855139796094808195088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047094341) (lf 1564752) (lf 7047094341) (lf 7047094341)) (node (lf 13429734148749317144620) (lf 945857082320945188) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7453250302387237781643) (lf 878294295977984016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 8264979100320919928860) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12470404365078690807826) (lf 93467615510536) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389599349) (lf 97867943788586) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161436819) (lf 107213659013160) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 819749698503360556) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 8560054939110678544396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 129755660517446) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939724) (lf 1008913531397734458) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399599773) (lf 8265123247394833252438) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693605) (lf 891813885987192852) (lf 7315693605) (lf 7315693605)) (node (lf 3408169) (lf 1044938474622943292) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378440712) (lf 8855211853688846254096) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12175328513094792527882) (lf 1099000916571226162) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 1044943972181000228) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 1008895936393117712) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 1080949680529866780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482323) (lf 7453286321284087955464) (lf 16443482323) (lf 16443482323)) (node (lf 1112522164304265398) (lf 8117414162626811232298) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429905047) (lf 1080958479508570156) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719529) (lf 963864886311043116) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843421) (lf 846753701128798220) (lf 1843421) (lf 1843421)) (node (lf 8657969217) (lf 129757136912476) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 1008913531800387648) (lf 1826977) (lf 1826977)) (node (lf 1581121) (lf 12818907144) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 1044953867785797652) (lf 16040927463) (lf 16040927463)) (node (lf 3408183) (lf 8707854102468317904964) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 864770301614358544) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832672909) (lf 1004421478253002834) (lf 14832672909) (lf 14832672909)) (node (lf 13577312605488510992464) (lf 1044956066809085988) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956875) (lf 864780749122306076) (lf 9731956875) (lf 9731956875)) (node (lf 7852204083) (lf 8264961092519480180776) (lf 7852204083) (lf 7852204083)) (node (lf 103367511432038939215151126) (lf 7969876220142187741192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 127555295051826) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 1080959579020197934) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 8265069186607118663734) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471083827036192) (lf 107756703219732) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3211529) (lf 8117540267814424346674) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 113262784872526) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 105015708942356) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 828755793682972708) (lf 8121032745) (lf 8121032745)) (lf 3522881))) (node (node (node (lf 756683911430455428) (lf 3473791) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964965) (lf 7084306414808068325404) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998051014) (lf 74772159561736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332403) (lf 6936804525309719674918) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035389081661512712200) (lf 878296496611885096) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7852040213) (lf 8855419032465845207080) (lf 7852040213) (lf 7852040213)) (node (lf 8120967257) (lf 828739301008506892) (lf 8120967257) (lf 8120967257)) (node (lf 114852675792886373586534460) (lf 118759872987196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237069845) (lf 1008913531129298998) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107771) (lf 8855401031261475225664) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 655380) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 8560262128882793775160) (lf 3473693) (lf 3473693))) (node (node (lf 417827) (lf 1080987068958376032) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 14966636582) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 15570108452) (lf 16846266603) (lf 16846266603)) (lf 3440975)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 6715371526736136437776) (lf 1384489) (lf 1384489)) (node (lf 7046995977) (lf 14967079004) (lf 7046995977) (lf 7046995977)) (node (lf 16175177963) (lf 1062950674377408548) (lf 16175177963) (lf 16175177963))) (node (node (lf 24740957921293) (lf 819744752043212816) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810471) (lf 864776898415689756) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 101164197019656) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 108863060230186) (lf 2023543) (lf 2023543))) (node (node (lf 1243008891726479364) (lf 837764099630121004) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 837764097012875308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 107761535320076) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 134153975529546) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 107214866939962) (lf 270359) (lf 270359)) (node (lf 105565801365660) (lf 1080981566367072342) (lf 105565801365660) (lf 105565801365660)) (node (lf 15906709733) (lf 1062950674377408532) (lf 15906709733) (lf 15906709733)) (node (lf 3162411) (lf 8560262131081817030716) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 8264925050528321617936) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197963) (lf 122608834707526) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 972888576092618788) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537279629) (lf 89619862323216) (lf 10537279629) (lf 10537279629)) (node (lf 7718002739) (lf 6715389554328785485864) (lf 7718002739) (lf 7718002739)) (node (lf 16443449541) (lf 9002812823478508863496) (lf 16443449541) (lf 16443449541)) (node (lf 66527500640313) (lf 8707746001783609655338) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416458889) (lf 94568939749420) (lf 12416458889) (lf 12416458889)) (node (lf 105565532897448) (lf 8855446056262632734764) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 8707754992490189996044) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 134156257230956) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826971) (lf 105564055994432) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705601568) (lf 1004411577682149384) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 11140382756) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 1098987168514834502) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 927820696129224720) (lf 129205167038635) (lf 129205167038635)) (node (lf 120959836651660) (lf 6272523563778688778248) (lf 120959836651660) (lf 120959836651660)) (node (lf 132507192107241) (lf 6936741474914936373286) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 963859940924637212) (lf 11745222795) (lf 11745222795)) (node (lf 3422855189) (lf 837761897721184296) (lf 3422855189) (lf 3422855189)) (node (lf 119311441649815) (lf 8560181037701221892104) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 107764488110136) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 107214061666350) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 8265006138411358617658) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 118753161674772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326221) (lf 9003056040948131495986) (lf 3326221) (lf 3326221))) (node (node (lf 12953329821) (lf 1008923977362178134) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 122609640030228) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 93463857414180) (lf 131957033582820) (lf 131957033582820)) (lf 3260741))) (node (node (node (lf 5033287691) (lf 92369916026920) (lf 5033287691) (lf 5033287691)) (node (lf 33538124849165) (lf 756690507358601244) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 1098953083653881864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 8117396146029278461990) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 864783498371137576) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 1008898683561574440) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843417) (lf 76971182948364) (lf 1843417) (lf 1843417)) (node (lf 1007735) (lf 134153036005436) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 107214598504502) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362575917) (lf 981890279936835648) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 15570108436) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 9003056044246666379320) (lf 3473695) (lf 3473695))) (node (node (lf 3020234789) (lf 123158389555296) (lf 3020234789) (lf 3020234789)) (node (lf 8486466157489704943750) (lf 860285396771553322) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 846774590507466788) (lf 16040943787) (lf 16040943787)) (lf 3162451))))))
set_option maxRecDepth 524288 in
private def p29822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e410d421783f2085a10ec1f9043909b60fd826c858f07f416342cb83fa0b2a256c3e3095908560fc821487fb0f7c1fe44ed8a9213b2275c54909d513a62a484e886330ecc18c431b87660c6a7f2c3b11fc90b3e0fe82ce859307f416442cd83fa0b32137c1fb04dd0ffe1ef83fe87f70f7c1fd43f787be0fda1fcc3df07f113962a484e489cf152427343cb875e0f2a1e6c3af07990f261d783c88abb15142ae50b18c7e3f9a28dc5470a35145e2a385168a2b151c28a45198a8e14622adc5450ab515662a285588abf15142af509787be42c283ec1fb20f9161e2c39096a033152480c503183fa40c2810c3b3204118660fc8618a193168434e50c78c8219a2862c1052187016c10c42b3842a086c2e082b2a18316842f090bf8aee1a723ccc85b0f312036412880c8f73216c3dc50bd80b6072a85dc6410cc542e60f18104a16f05940c850b583be0f3a859c1e5079d0ab639182ad039542c603185c707fd42be07180df004d42b62bc801b043142ae29e87390aa542a66be8ef902f634a2853c3b501b64022852c16f01ae072a851c59f0bc942860e98827030a1dee3ec877aa133076484c509f83c6051a2abc53d0aad42762de85e4999b18f431d858898e70ecc095831898cb207c42cc85b10b1316e6398c6502fe060462d4c6598f605ec6324c7398e6318c0be8ccc963b0f8c1ee84c895332c7454f8a9906da2a3a84dc1630162064284cc53d0e72154c81e8adaa1130f843028588963b4224594836f1639425e2bc801b04350d8e1d88362a12b06bc0dc814684ab17c403d856904aa20bc3d2c7cb0f49424e845909183b606e40ca508f80ae086a846c5c50b821c8a845c1db028d42261bc838516c1421e1428cf2a10b04ac18e508387be16ec1fd4ffd83f216f410b47a99ffa1ea2840c0d1054919d62d98675060615a41048755105d0d961d88364a0ff05940cb507d8c0a0254136507b8e4e1a5c37842b5876a0ad283cc3af03be0f2283bc2b120eb19243228588a0e707d403d82568f3f09f43cf43d18e7e0f42838c12d09d141be1d8867f0d060d9a836c03520cd41ae0d781b9029141a60fa808304ad419e2ca83e68f3f16542f883d503ea01ec01a82570f3e0f9a3f0c8190fc141960d781b9029d1dc640c87709fd3169434e47738f961dca415c5750aee1b823d0c5c71fd11d9624981d70e6a14f431b83ad01a20d0440d882110ea211c3be87a910e61d944229061054a03cc07a86590cb609342d7804700f600a42f8858b04ae1e8c3d0881910a21d3c4158791001215a410481230d4a06b438281530d9a0d92831c73f03da0f3a830c637075a0344151484190d221ac420505f81b6040a1dfc72b074e07641c383bea0bb18dc3088658a0b71cb41de50598a7a1cd424985548ac307a41e741078e7e1582080c107036604022b0c54503da158282bc0dd01fd05466f482231ccd05360a681b102a1415608b84ac86170eac185503b874e40ea829c3df00ba039c1ff50518f9a413e43a87a8a09b21ac3ba504b83d2412606d8104a08f37bc7348223195108660fc82189fd307e47f45045875e0f42821c1590a15410631b865a88f7152c073847aa07f1b5c2518516a07b1f54411c825104540ee0ec83c0a07304ac0f28339029d40de36a815f069540d61d886dd0c761c8a818c68d022e0b2a0cdc0db03d203f20ccc199035e066a432c5692062186a3abc78710ca1d5a819c6410ccd20d681187888e931d2441a8616a06320cc4318828a05f194c816c5ef0c2d40ae0f2814a8edf076c0a5474d8fbe1d343b7811ea0530d540e550278c3640963ee902390a220d280fc18d01f6032a3cfd01f0f3d408635a813706351fa63f4901f90c61f6a80ec7e910c61e1280dc6610cbe1c8a80cc6b5026e13a280bc1d3035a154c3be8875103540561ed86710216126a809c83d0edd4046053900f8fd2218c3ac500d8c7e199a805c1b303620ad438c831ca013190415a50078f6a21d442a466b8112032a30ec5450ac118662de823d062a017c10d45638c3a158c30c46658cca1c2c33550058bde186a23dc64b08f5400e1da82b2a003152c325847e8f27152c23d47558eaa1e4a7ffc7050cb621cc7fec875107d3fee43187e89ff3218c3cf4831825a072a401c74d10051d163a288309fef1fac42888008fdf1fa44318832855f0ed415747518ea21fba3c7c8630f1d3fd607b8ff390423fc64238764826704c409a8026825f04cc09780269fdf04a40938026879f0ebc1e74fed81a203d27f5c6670b3e19a27f4c06304353f9e2a3843b08f53f961ca81df079d3f8e3df887510cd2b6e1d383be95ab2b541988323065e2b6a56acad516a60c945724ad5864e0ccc56a4fe19a1a0a0c7554fdb99e637e413e8dd49ec70a0c697420183e208027a4c1f90aee0b0c10e42e985d23d247ed4f4b9ec63d2c16882e51c093d2e7a582d31c493d267f08e2d05a63d3a174cf4905d20b441728e0c9fbb3f7417482e51bf53f8616b82ed1bfd3f7e6f382e11d953f6e7ed8f499e920b741798dfc9e93388416c8f489fbb37941798eee9fb7383c7a082e11ecd3f6677e86531df53d8e7a18e1505b23d8a7ebc05b00be072a7eac33b02560532015c02b1faa00a40168ce89fab00ac634803318b500ae0158031006e31727e9c28504f634327e8c27b050237527e7c1d90779) (ReplayFast.packedGroup 6 0x18dc068881b1042413c7f8884520c2469c07951bb8ebe20ea8dcc24f1d3546de3568722a36b18e423651b38db20d8c8d8c6870e4546be0ef91ad8e7a0f3a8d5c639054546a60ef907ea34f09f432c51a58faa208c2ab51a38ea21e028d0c6dd06c9467e24e85170e2213a28cec0d10c6e41728cdc3890e5a2b6a8ccc0d101e5465e292872b0aa9465685982590e0e1c2c1b281bb229d410641088451fe2206c82780d10c6e410442d822b01e9464e3898364a323055c8c7c6d30699463639d855ea31717ec134517f8c82036c334917f020920c62a48830a3131cb48c251878e7a19a2852c73b2149461656d86f3230721343e751818fce20828bfc23f201145f6127834ca2f742c421d80e501c214542528026a2f3202426c51778a72078427f855a8f071d7c3c1512d82ce44b28bac167224d43d687a8658a2e703140c95171886211b2322c2af056a1914136516fa09e1d828b6c1c1028d45ae06a846ea2d31cf488d51498dbe146a88dc1e52291055629286110e56074c88d8554817305540c240ad817202b4013516780ea04028b2c4f107de458e354812509b145863148664a2bf01d407ec1e301f94576249910aa2b704ac18d51058c6a44128acc0d308de104c32d51578e7e07b48a4515581a2454e56d911501e5454636c8169058a0d9a8a7c259200545360b88518a2971cec29b90f6a2930cf482251478ef621c28a2c2831a29450e0af86d5069945060af850aa27f06cc0e08148a27b078c081513b80ae086289cc43b0a2944de8698554a1c31cec87051358b7a0862899c5bb08ed436631f80dd0cd23fac86c847ca26318d423640ff837603fa897c1590a461b44285512d88761462895c8350c3544a6064912783b6064a892c43f012d43c6369886b0c6e093c41f904f0f7e43c41515123817e040a852c1e121494486424865aa23f0514822511d887619760b886df0a31195e32e86fd0cad446e40e8821109a211437987010cb1446639b8adaa22f037408151158ece1f52889c0db2005444639c8adaa21f05f46bf510d81b6439a885c739220e2b6a884c14d02560cfa883d03d0aa94416069846ca2073fc407a510181ba42c287fc5a10bc943f6422865aa1f7030423350f98c6a0fbc237484b8fae212a87bc1eb0abd43d68748556a1e71b9465950f1834a0d32877d08500ed43b627f861ca1d71554874c8231091439e3209002a1cb192c80150e383ce157a870c4ff21bf079c30e50dd8c720a9286dc5a321b316ec2f2505b81ea416c32d47779fe21dda86bc39305994356368850890832104379414f8382053a869c6f321a3213440e50cfa0b243367f980f4a19708ac6fb43d1875e0f42852c5390abd1e963d28782a10f3bb474c8edf0f3e346a842c05300aa072a840c74f0f0141de2cf85e09feb124c7fa9058a0cf06b4416505d81e6196482dc7691095410e31f847ca03f02cc013501781a603d2805c62920653f3e32082b090f7045c34682cc90f31bc42c986f28ecb0ec43b242ad876a0ab212ac1f504a921de29e9016856707e415948758766421233ac1f30ce921ce1da907690d71ca482e48698a8e4292431c281210d216e1d6908090a70e9c82d485187aa419a427c73d0ccd211e29f9042904b06d48054819807a407a1e0c3a707810a8e1d682a284af07d412b481183aa3fb22aac53d0aa90c361d5830c841307cc104420783e6081a105c1f304150a961d682a485430eb4150443787b210da184c3ab06110d261d483488fb30e9c7e743bd874e0ef21ddc3a707750ee61d383b887cf0f541f3449987b6126224bc3db092d142e29f850a88db150c236477d8fb21df23ebc7d90fad1f263ec87c88f7b1f643de47b18fb21ec23cec7d90f391da63ec8768835b20940d64779904a1de23fdc8250ff51f2e41288108ecf20943b340098f9600223c6c7cb0f191d7e3e5875e8e9f20643a748179032205a3aec8190eb9201640c8804908b211c42247f9908e1fe23f3c8470fcd1eb642387ac8f37211c3cd467b90b619ea404c85b10111f9642d87e4909b21ac434480f90d6203a3e0c86b0f811e9e43587a6905321d4414475390ea1d4a403c875100d1fce43a87f28f7f21d43df47b590ea1ed241ec83d109d205641e88148fd721443f5475b90a21d6a2b4c8630ad11d0e43187428fff218c3ff470590ee1c12417c87b0e0920b643c8704905321cc38246ab90a61aaa33dc84d0cf515a641485688f0720bc2b44781905a15a20d6c78103591dfe3bf81ac8efb1e0c0d647538efa06b2004c75300111d3e3a780088e971d2c00447478e8e00223a1c74300111dd60e9853d0aaa2074435877502ae061443486d30de2206c43a87bf05c60d2e1d4834a869b0ea41a645098a7e142226bc54109ad13562a084d489b3150426c446f8a8611ba21ac3d9086910e61ec843889370f6c24d45538a7a154a2a8c53d0aa142ae0ec90aa87a307b41e8508f83f2423a838c54920e142260fd9088a0b3075c82c503b8e7240ea834c5f320d1417e0f4905ea0ab1a3482a5037875240da81fc547207d40261da900885630ed415842b7876a0ada23fc54b08fd099e0fd826684d707ec135426983f609a2289c5470a25111e1f0844688f3152c23c44778a9611da23ec54b08f90c761d9831c863f0ecc18f436787620d9a1b0c3b106c10d7e1d8835e8437)) (q (ReplayFast.packedGroup 6 0x140c957849b0ffe1d62919c34f20f930d62bb821a985b09ac2ba8218814701f40514c2b828604f40e54c0f82ce146a5ffc34f059910de03e85ef086d2f862f8827d20e52f66187821a97af16bc9194bd3861e0b2a5e6c6b524c50a3e5f292bd051e2f3416c82df17b12f365e982f118591e360a4824102950a3e5e38be5181e4af43c6828f25c51e36970878d17c20b7c61a478d8b3a00ec1f387e30f1a2ffc5e98bcd04ee2f5a5ffc2df17fe09dc61552e5843e0cfa971c3b1075e0e728edc1d123b54b8614492aa8cf3043433c4bd78b3a00ec1d983af04020b4c10f833f17ad30ae2ce803b07660ebc1f387e30f1a0804175821f067e30aa33cc67909354b7e95f882c8c3717c430d52dd8fae218296dc73307814b661c48b1ea5af140c24d52bda57a2f9296ac5f10c2d4b4e1f390250c2d1f863f08200a5a30ec41d992b0a59f007416352bd979e0ec41d982f705921a0c61347e18fc21e2a8ddc28304013ff603e85030871308641a861697eb2fd495e8c131842102c60b4c219ffa3082802c0a723764012966c7a30eba4aba7fec3b317ea0ed47fe823f038606d411e8146a5970a6414885fb04dd4ae62f987a520d11d161d883b3076a09a495c82668bb31d142ec47a9a5461ea442d52c9843a015c12552c78afa1a72962c08904dd01ee03d80a2a587181404a826ea58317cc21b47578eae080295fc54301aa06b295ec3b3076a4aee2e3806304394ae62ba801504394ade02c83fca56b020c2f984388fc31f841f352b387620ecc167c1170d1a0b3a955c3b1076a4aaa8c5c3b1076a462a958c68305914abe03d80a6a55b1d6c3c452ab8112099a954c5bb07f94a9e1d983b5254b015c10a52a38c6e1962950c38310a54a7e1d486d310514a761b881250d520aec191830b10a61ed43e6529b8e6e454e0ea9152a53307ec0fc82b0a3631a2c8d852978da61bca94acd991eea0bdc70a425b804e42bc12d52938e7643da948c1e7025a157438484eaa51f1a8427a86c0a51b18dc248865aa51707ac944c73b0c394a1e3048666a36b03548da50d1825a0522405c7090e32198a403c51f0da21cac0e99197071e43420cbc0bf03ba065a37ec0d31016201c3fc881b08de1bf4939528583ca0f22941c1710dbe145a90dc72b24354a0606b80d9004d49fe0b18161238b01c48e25115a22a0f0293ec1570da60d2a8ffc1ed23fd49ee359831ea4f31cac28f8554a4ef1ce4939527587320f3a8ebc1d70912475a939c1d7091e155a186c6a9024a0c328c8c391049e4642938c525030d49be1168df6a4db327c77582311bc949562469254954b12342408aa4a4d734ac1418df6a4d3346c1418de499df174457e4b3d82fe06046774a8995122cf42908a909513147c2928a88a4cf17445834ba189ee13c45cc851f174149966f98f310506349a931c13709d9498636891369ec737ec7b18f3ea4bf1a843624115822a04440e5525d893a13925b2c6d30da22d925cac3b102ca072a52fca5f090a12445ca4a5f94de120c52f525b8a7603141f58466a4b31c1c36c86dd1fd6162226ac1bb07da11cc26a84950a29495e29d91732446009a5c8c483172149562408b94a4a7192c073847ca4a309d45f2512582c60384892524f9bce347413a8e9aa4170494905524d86da093c8a1524b869a2b6c924c7c10f9d491e04492458bf609aa828d051054544460ec911094d7490c53584851721490e247848114bd49061918a46a37f07548308737209e1f341e0514da40e05c48a683648bd320a48df45e78bce15ac2f4523f81a6073c244923da32e48ee7f980f2a3ab1cd40eb91d4a473049435481ad0f760c2a109c0e304260ad215fc2bf057a1d2c401849a8eff1dfc0795237807a032a91ac49d09d148ae915816b058d48ce0238208a41f192c9075231855e070418f522ba06248ac164522f8c0609b2916c6d10de548ae3458516a4531fe4410507f81920e5c83f52278a760584911819501920e72912c3190d5e0b32911c1610325488615d9036a43f04dc275521d825a13aa90dc55321a3434437851378e5644da90cd0af0569485e1f183e10a29485629d8399242703240cc521185763b2a907c0e7056948360b28194a03f14ec0dc8129024e449c8b9901ea4171aa4185520988f641f48725207888605bc28c5205829a01cc7f7814aa38718d43b087670fe621248e151fb887647ea901c729039e184404f905ca2f345e43fb520182d6072a8ffc73f0abd47f627d84eaa3f71c1c38591f98a3206ec3c94b678da61b445b351f7866e41148f7c7090e1647ba8a3d147030d47d639f90eca3e714bc2af47758a4a1dd212dc25b200547c60dd8518a3db083415882af0e3247b28d1c46f08da16b48d18438a3df083415a91ed83820c728f5c5c700c60ff28f4c49d07f946561c99194a1cb039c87251e78ebe1f8a05cc11b017147960f0918ca3670ec48d951e3a1a2154a8f0c1bb0209442e0ec910aa3bf035c081514d84d6099c302914ca3bb203c40e51db95b647660c387790fa9475e06980f2a3ab18d4069905ca3a73bd479482811bdd474677a8d2304fe37ba8e7c73d2165473631f9186a3971cf42b0518f82ae463a8e4c16102c6009a8e3c1690395463e1be918ea38b01b401351c388de103c32d477f9fe21dfa8e0c80f0fe946fe41f8658a37b1754034905aa34f) (ReplayFast.packedGroup 6 0x4e4e0439392a75f4ccc1ca866aa75b21ec18f53ab8e624dba9d4c17106cd4e9e031821896df2dbc2408b80a74b1c2c88d4c8f990e323a9d1c3bd27434b7436452e38d2e4b8c2ab538783764e1c157539f82e2059c1d1539d80c2137c1fe539b86a20b329ccc2bb1f7d4e5e39386970d894c0e0059302a7034e0458a832316514e561a793329b830b8c6e053938312032a9c8c2410bcd4e3e19e85e6a71b051409c84eaa6f307649bc538b89f20fda9c1d383158946068c08556a7131b243f3c7e710b94e1e1aa80910c894e161aa826ca7070fbc5635381864e0cc4586537f83b24dba9bec3ef09b14dee855903d0fb14de639c91a50fb14dde0f49044a6eb00740655373817e0e929b8c11509594dbe27b8791a022155a3adc20d252102a63ad8790814b1a8c364400181520004052536d80b2420a632cc650aad4dae06d82ae9ecf1a5c1988f66963f4dac1c1836b163d4dae58c837716554d869b08acca6d3036c0ee8104a6cf043c165536580b20fea9b1c64b1ea529de573839114ed4d862e88acea6bf0014053535d95a229d41c48ac2a63b0c3c98e8bd8a6b70aa4134535982c20462035c02d00d545662489158821b07dc08652b987b24ae212dd29904b548e62a09238a4b31c4c92c51c38906470a12ac27d04a91a6e2c9869aa6af00e41f352618a3e498237ec4850df91ea631b87a8a3ab122c8ea527183a649c28a6c6df2299407e0d8901ea1e30dec878515583aa45523bac3770ee94d060899340a677075c99d532d8a424cb28ddc03323754d5601a83e6a05f162c81752bf875a4afa8b9c53b22e543e624190f8a2bb075c8ae5275847e49d2970c73d20892f5e1158bd6a52304ac970527d89fa4a428fac37d24f9466e0e8919aa32f07b48fa512d83a6465a836c53522590f561ea906c8fb31ce43ec5247851a491a9a9c0dd20854d460d781bb02054d3e9a7935113420dbc478535186e20e2446a534f930a270c1be88d6a69b07f40fd934b873a4d261d2934782ca0d9a9a2c64504cd4d0e21f80e108f1487e35a921ea4eb168484e526f8b6e16e43914fcb83be49d27d6c5331f593efe351830a9f7b022404290029f671554914846e9f5b12745c6c1670a2d07860f0855a94b32964247848517192966532848114b13eae0ed81489f530bac1778c8e9ebf1c64389868f19993d562bc85710bbd335e2eb85d112112e3e03083f894d329a420c840d1f5529a666e840119ad29760dc81b10325296e52e8a5b090a12445c74a5b94ba296c2418a688bfb17f42234a5d891e12342408a5c9ea716fc1fd4dbd80ba072a66fc23324dd336e2428b6c96af12145ab4cd59e4632b40768d2699a7077406c81ca8eaf334c3ab8cdf0826336a3abccd30eae33542058cd899a7334c66f8dbd19b5334e3ab8cd29b7b337c2128fa899b7336c7d94cdf8832337a6d7cdaf080a10047e54daf9f8a105c7df4d8f9b1e0b7c17b8f549b1f36cc1708d8a9b13362417082df1b5d36266c482f71ea5338e6718f5f05ee363a671c2e105be36f266fc41f080e3ef266dc425081a3eb23abc75719c6101466d4757882e100466f406b84461d5c0354bb797ea088c5db5341837e06f48d882cca67f152c06e81caa62f13cc98b42fb85760bea8acc63501a61f543e987670ff621148ac80f48c87190c2c4533d8a5e10ec8fd855f035e06cc28c87130f254cee06884932476416299cc6110e52196299bc0d3091618d4237533583da1cfc2ae5333811209b2900c1e310d247142a39200a66307ac081532f8c6a4be2996c15926514cae0eb848924f14ca60e98186a62f1cc492f52d7904e1f5c81d4be985ee0b8c5f4509797ee103c84b8bf707da4c5a619c10b25ad2fc661982df17e14c9e19c814aa64b15242a393238d0212b2990c68317a54b1e341869ca12f425c25f8c10a12f10145fb4ffd8ada4b1a2b3c5030ace3ff2554c52315512fde2a4854b182a425c5fb531f838a06dc0a4531d802e0b2a2d6c5ad0b5630542a4854b07ed4c6e11d908ea6330224135531798a2102c6214b99899e2e627fac30f05912fb6207840518792f560eb8ff4974f0b2c1b34ab9974e2ae23bdc77b105d1a6e372869a8f3f0d043cf4ba7974e14845d64bcba61e2fb2401c59104011e062fd826c8ea3076439c83c1207a42aa3a5cbd505c22f2a24dc5450a92151c5d284f11731001e28183d91ffa1fb43a888030f02001c24d410d87b219e4086874aa62b141c2829066a62717ec31646798a0619e25ffc68317fd479e13e92af23ce21423a5c8030e954c463a387eb086d404663286c88097012c3a14439a02210e2987c5490a964bb2986c10b023d4c2e1a0839ea613151c2a59307812a181422353058d060b323a6c03102160f6c3a6906ca60700540655301869e0e7297fc5490a8e415297ec5490a8e152c1fb83f90aea005422347e180761f828d5c0d523554bee0e992f70aa9414606a863920a143f687e83c0a5f31cd4249905925ef43a432d52f5833e155a979c737077543f687e87d2a5e3076439c86d10a3e0e0c95092efa3061bc282ac3e320a94bb602c83f8a5d71cac37b51858e5a1b448c252e98bde4b4e2ca92d2a5cf07e412252e398ca1b12970c33b063903fe0d780fe840f014410352bd8f820d2a643cc8705c20b8c6344c8798de0bdc64345678ace126a931c10b02fa))) (q (q (ReplayFast.packedGroup 6 0x3f467818f0f080a3c9a755cfd11d5609cc6fc54979d363bf413b8de6a92b055c8ed54938e66520c1e05491a78e174497b53c18ba2196a5b7cb6f091a4f02a47c737078152363518308a9171cdc32c54898816105c78050e9a1d2195a35dcee71e5e1aec79950f58e6a43d25b4c1d90e72155c81e91108cab1cdc32a884b223101ee13a807a952f2da41b88389152d2da65b4836f15694fde0608460a4ab045c2644b9181824cc25b5c36b16d5298e92a8b911755298653183ef14c14c5e2d292c6a5c71b2c27d93f69f631cc49714c658e6213cc6329316905f06e40e080971fdd1ede3db8fbe8f7b1c7c38e85ff04de3ec404681ca87530ea43518327057620bc3de87c9290f3efca42c1a30695520e96e86c6a9034b749cb547f8c525142a3ec1fb052151ee1c78a56a8f321ec5e652bd80a208223dbd2bd0f6d3f8e7f1918e86eb0dd41bb8aa0a8ef0e0c1bb8b60a3c71ccc8f154758d2e1c9c0ea833125424b7492f547389fa052a6c9cd931e820b7c70753b583b2155a85ec24b048a01bc10e4ce18e3e1c7467090bd043903be07785548f231cc435084f30f21490692093b514a949061989240a8e31a8c1958ce49f671cac7d9546f83ae51ba9bfc73326fd51be398848f26dd51b61c183811435513632f944ca8d7120453054698a6212b42644a4596ae291266dccdb14a1478e3938b849b2b10146ca4f5d8a4a478a6ddcdbb1cae0b7c7ae518184ba025a7d8c0911f6110b68c0842ca8cf1744671464d8af6160432654658e660ef2a31ca9d16be0df45c254618d060b2aa2fc0dd08f14e8e398873317013f062908b7e99cb1ccc9d14ce180be4bd266ecce119ca10942058cdc99cb33942068fc099c333847dd84131f8d36de6db8e509f6317fc1374a6994d233847d884071f7551762d193faa8b716fc1fb54598e660ef43e88859014a1b24350896ca8af270434b89c4a8ab0dac1c083831535504e0d89412a86b1a0ca1a545183f60a52a27d44f28a227eaa27c4f7289d514e0608100a8a313c44f2544f89ea277a5acc6a116b151362cf93fa9ecf0e0c7b351d983a20e048ec8fb4a87f1c4c38c85830d1e129c01352f58e3e1c4c38e870b287d1fde1f7846f0fee1fcc404881b25ea4df2a25c087010a072aa24c04101954e1e38f871d05520aac9c350298e3e1c74a1393dd2051511e5138481144551160898351058d510e02e83fa95e72bfc2788af2a71b4d949c654418122072aa1fd08d04392e7e27b84f1173d50f624089a6a8770b3418f543989ee4ffa8f0c1af23c150de26284cd0d021a72a1ad1f7099150ce012802322a23332a18c13723ee0c7aa17c1bb06cd4ea60fd81fd135a4ea44c2542d8a62144aa07c1b1281d3f8e7f19296a857048418f46ff8d2e1cc437f48778a42056443b54298a624a0aa13c5ff04d12e362998b8ca84b4b743ec54238a3a132a918c1fb03f207f4918542189020fbc2ab922922d5507e24793dea7e318f431f87190d9604b427d93f109d63334a0ec01907f5506e6478c7f081a36227dac1d107020ef26d7cdaf1f6950660eb84890aad4efe19893bea82f15dc2be864ca82b213483d541383820412a08c0bf0a764d440c9540f8382040aa04c7130e320b0ca04831ea81b127c27453ff8e4e4ffaa05c4b520e14ffe0e993fea81306e41b35407894610ec28954058bea18b2a01c53b033150062ff9318a7ff0e3c29286970dff1bfc2a953fd8b6e17829fdc5b70bbd190e32386428d9713ec36553f9951a0e245a353f7a7e216229fac38f150d2e362518b8ca7e713e408353ef8ba24fba09ac4e909ca04d41fd53f187c60f7c27251f783fa0f8c3468588904b0cdc8fb820d104924f649d893d0b1124d649989350b114fbe19580a49c0f0b8c70345098daa057c2844b37a7de2d042788b36a7df13dc27a8b32a7db17442eb8acca7d71a3426446fb83f607e49b546cb893e41c2363c6cb0df61b1a9f4c0e903954f8634b873127c14f9e0e98a10a7cb1a8c05282bb26de21540cf87b51f7d47f609691fca7c704b427d9234a7c31bfc2a853df890228c237fc81f103a216442686c50dfe41ea9eec08d04d545e606a812522f14f6e3698348a3c7478c94b53d390b2213434b93d2a2f30fbc35491789f730e0c9e24faf87122a2a6d7cdaf1f72102c7d750c5a27643129ecc34f04d14f5e3988556a7ab189433250a1803a005c0744e0b826e0c7a701c12509ad363e850855499c7338c7018e0b1cb9323e6c78e491aba0b8c7024c7f98fe323a9e9c6ef0dfe1b12975c84d25d54f4602c84789c170b8c17b8e0aa79f06bc28b5179a2f211ba9e6c52507124dea7dacdaf1f694f2e0dc831ea20f1ce488387d8a793213442b53c78e6a155a701cce31ac136266c48e02a70f4e1c0e553c589024de29e1c03b07cd4f062418b6c8fcf1c7c38e8719063e0d6c0e5442f8fce10ba9dfc38126f501ae023806aa77b04dc18e4f59891a28d2077cff301dd081e2da82069b6f36dc16f8f58a737044c9cd53bb83a24ab61c48852997f14ec8934cbd890e2b2a03dc033197a01ea000c033000232f6956820098fb31f416f8cbc990f05648a3922c98ff321c63f82df197d4ee69cf85188ef714f43bd92708eeb1cac3ba53b787f6038c1575363a74e018c9b153b5864e29029d9c18f07494ec602f821a9c0738ec6ac82e31c05) (ReplayFast.packedGroup 6 0x7a41e4553d8b42177aa9dc5372a7307ac2ad5183a3062b6a8fcc43b23f154de0e3847caa6b16ec95b55338c8e0fc423e542d82d6009a220c441285954c60f39288aa5f14dc7eb552d83c652528f8c47708f21c4c8f8514982e2452236bc6d70db61622a95c63f0f2554a606e847caa4f037489e5525a7f6177c2dd847caa4716e43568588902f022c01347438112009a293c8170a4d1566042808b0f25095e39d855881033fe4040825702b61d0a883c1d9220d547e031951e9faf079c2ad4d879fae08726abcd5705ee0b846c355118e7a1904a888668aa4314b48ff551f8b8e0fea917c6b109d538061ab922e9aaf355c1718e00aa2b19048049515056154762ba856d0bc9546e8d882c8aa231cf488d90630c821cf43338feb07a215141d795110bca4294314926f06ae0e8aa8cc6890d0a1c8aa8bc6ad0e461a24276551581be09b2a89c5bd04355446a8782b08cfb19fc33e8722aa1f08f484e550d839e0e4404f8186a80f1b5ca03550b83aa54261c38adaaa0f07541b68adaa1bb035486e55058c72081442d55038b3e177aa80c3ed24a553fe31a848b0cb144560ea9114a01f028c8078436a22b445407a54fd8e7619a2a7cc73529f153ee397849329f2207c4108859108a1b04381865aa9f3075c2498556a9ef064c04c828ea9eb18dc0688f76a937526c6568f2f083e3c12a4dd49b084e106c6514e8f9d1e39be737822f045236faa79c145292d53c62fc8446a9df170c39154eda4de177aa75d4cf0bcd53a62de82429f971cfc7e554e781da34baa72d06b0325538e8f582b50c96516aa70c5d319c5537e94c8027215e015c15a54dd83f20adaa6dc011003201daa6cc1d52101535e1f083dd08c94c8e2669323098953560ea8adaa2b3075439b915915b54f0639793c0a00f401c90554d38256051aa68c05d08ed533e12185bd0bbd5336a5085bb0bbd532e29c81e0a83b15eca0e54918d4213d49be54438aee510aa42c56b0aea18b2a31c30f023150c603b805300b211f2a06c48b25353a3e7758e8f1bc901761fe805d0f254ef602c8076a7434e841e053ad839e0e4404f8c868f6f067c0ce87b686171f443e687b90f7e521418553a78e5e1234a4853a3826e487c80c8fc727593f667ec8ef4a34b1ccc0ec903b09ee46929b1c7130e0e199a925c12b063d44661b6824f0e6e18dc88c82a30342069492551198f56413c3e087cd069a067488c535ba12e308a98ac5bb0bc54bee11e85e6a5831cd497d51e382fa06046b7510fa21e34aa5d6cdf71bde102c6f54a97952e518a5d1cba3175a148c5584a7b9602148c53d51bd9a5609d475451bb8e62478a8bdc6ad281945ae39793a2a0ef18e48b54fe18bfe4d6a7edc59723752e3636b8b8c8d971ab43654fd38d6a4ef27e3c5c7274d0f6e29f9314857f0f6c15f4f77892246f27a9d21722f53b1e7758edf080a3b82737ce6f044237da73ec5c126c538667bb8e19044a39f2762c65f20ed3a3e1128e629ca3394411782291b95394672882211d1d3736114822f1b993a1674282251c4139fe73f8f79044a386a35ec6bb0d7a1afc79e4ddb9fb6522c7f082751a5935162db85a30bc534468a28ec51a8a09d47234cfb99f60a0c13e8dda99f7344413b8cfa9d8708dc6a6c7990fa133e67e98cf89a1f396c7638d4c99f33ae467c82771a1d3ae614192c09d1b50c480c4e4580b23d4a6a0c139039501ee7228e8d1a823b0c7e38591044a01ea715ce2b1a7609d475c54c99be63cbc1128e6aa98f3ce476a82e31af9531602b94b8a98706e428b4eb584ea3ad265eccbd159953067d38e8b044a38b2683cd2b044a341aa5ed4bd1df552fe6f78f27044a39a2a5ecde7044a3992762d1451d89415e0f590569f9b3f34a5dc329066a2d6aa47c5c1042d43ae39a90eb0cb1212e425948ea28b52ec13b9144a97733fc13e8ddea9173f6c13b8fe0a58309f41428dd8997b32f45625081909644627e6cb83065a2d42740cae115ae0cac57f4dcf9dd63b7c20f8c9e9097212ca454dc381064b0262fc27318bd08b611682231d0933061138dd2992b09e46414c9380a24202648cfef213d2c3619a832d161932361168c90990316447e642338466324c6468c8104523222649cc93045e088464a4c9399263302119cdc30466089c1168dce9b873a046e1822b1c393a0611882231d0152e62e082189927089464954b784ee35a2a5acea504ee3cc2a58d0cb196252c464250cba96a432c6df54b58462088c73754b3996208bc64254b18462089464854af9966321413b8c96a943528478194af19455286a5094af08023292a50d4a1195152be20684191e0129a6a558a68a95b32b473582231be552aea558423082a328aa55cca9083a3c0aa51d4a31e4552a679482771d4141de2db9076a94f3aa477d82731bed5296a528ca91e4e107c78154a5a94a105c2128ca2a94b32c420c8f08a92b504c8f08105267e510a579c36f29292bbe57984f509ee2bba7c3cf87199e331420b8cc89f0f3e1c212841f1f093e1e7c384191f2d3b1e13a8ec6a94732b420c8f04a943101c787549f9dbe3b842038c9ea93b37bc1418d22a92f525ca4e8f1508063c22a4ec40f08363c02a4bcf111e0a10147974eab9d56525aa4dccb1083a3c22a4ccdf71d5209dc79d54899d3a09dc6f44e9f9bd609dc74f4fd19fa2522478484011e29)) (q (ReplayFast.packedGroup 6 0xda4450812311493f0e449921711693ede2c1857107ba0f8c34e84ca98c70aec8fa4c5f8912124c4e94c5d98c6317c62e4e099cb2382416b8e1a9357027c0ff8cf2908f44c48e0884692cf04b4273452f87be0f8c35186a112ce2f344d540efab1e22a4ac389a707ba0f841f1852f136e075c2449591226e119404c80ef124a032446c89c522ca149440e904d28525652077d58f0a5e26dc1f083dd2b2222a4ac389a7091244dc2328021002609c406589c5242e26bcacb80992b0e269c24481d701a60f741f1872b22ca147c36880ef10423fc47db959924361a442654fb787ba0f7c7e184071f6d44de0eb86090c5224944e2872b22ca2074426913711b2485c4d7851f275944de2929136a2cb44b493c9164ab37485c4d75591ab0e269c454958f0a5e26dc24481d70a3a56443048629124a27143958555103a213489b88d90a6a26bc9d6c38d245944de0eb872b0aaa207482683e107c60e44a8693ad226e054c4d786cd0a35564629d9590ab330a148eb55918a3a561c4d388a92b1e14bc4db848903ae23648198725138a155440e904d2b21565e27b89c0ab2b261c8a489af28af515c403559380d23182297c8a90e76564c81989c50a5e26bc85288d90a3a18243148925275a1c9c4e05593a14a00841ee801307c2117422f86290195564629283dd07c20f8c23080992852261c8a489af071e4cb29d3c4f7274d563eac7806707ba0f7c7aa8756ab1f26ec45495910e6a563c4db5591915226ecac389a70916034cac789b703ae03d47f88821238653e2ac7d587134e18d424580d32b1e03d43b3884927822702ac7c1cf2b1b45dc46c558b8a6a485aac3c64b2b0d56264c386d1229226ba8b2c9af242e236237ec3ef22ca13c437e558787be0f84073847eaa0f0f7c1f0863f08fd40f639c9277207a541aac2c63f08ed485e0b39216a2df475c8b791aaa003039c80055838c121172ac0c2e324bd55fe3d0920ea73f0cc45674e0d83b62e526b1c1e50e7a0ce4822482b90560bcc6c8482b9056358c16e8d5290570b6c17a8e0c86b34e7c1ac882aaafb199c334957b8b76428aabcc48f09ee0cc49bc50b7872e42daabbc5c30d6a4adaabac145299155ce19c8c72a30305b48c04d8f83a614846c7557186e24a5a216c4f70bae10b2ab7c4fb20e144de29281d3226d55b61ac86e0a5d7024c2234d578c7e3912328cd570ca14ab629292ad07124bac3e74a0da79a28329f4d44b27d13a3635a8e8c9b1b36e46af82e11b1955ae31586230b11471e15391c70f0155a63849044aacf41d42c485fb2005559670083c50e45558e08b9018aac31284262555f873241e2aaec4930ee9556e21e8792aab30e3c5b155578e16444a3a1c1fb00b20f7c01e8742aaa317ecaa85469a8d2133250fca210656287aaaac29901120a4aaa9c7090e3219a2aa8c78104d2023415a554f81b60ad2aa6c0dd2a55551606984f121f248a4a7c54f183a614842aa428d8bf60a3499953d783ae4f5aa6ec4ff1fad521e1d586a310594ec609593b090c7218c6fc827f1a59382e35a8e0a9c633b6c16f8d828ca3194471852cda59a2f8299ac1e529a53d3e2e893349b4f15dc2b785de9b0b0b8417982f71b0936466c882df05e23d3a6c8cda705b23642a3cc33d250951061c786970ded50a60ab837d030d321e2918c86a81b51e481053e5a8aa0dd454a511f83ca447a8b8c7d50ff6122c31a80d322e2034c24587d50fa61d9c42280f329fe02643048462a7a70aec7a051b78a9246da9a0c5770ade1792891c0db03ba448a998c49d285149c606d93310e764a4c22d86668d571d3c35546a789164202352c0db172109563df85250da6055c8c7837d253e4a5c43c92710d4a1a9c12a41a183be55120b5c16b094a145207bc3a3079d03c607881a101ed4cd627b8735091a4f9297bc72d02b2148c8ed51e381a650328eec55523ba142a8bcc63f0cd143a60ff8c84a0571cf41e54f51891244b275fc2e31bf5398e39e93768c93036c9b59003039619249d84e2f892643a482c4da986ee048a69ec267011a510267dc2210446327a646cc8d1cc5324e31b873529f2124c97b47b78e6a53e424991a68f67174c11b476d8e32531418e474988be53c4233467b8af615cc2ef46519aae3d4416f8da88bc315e42b885e08bdb15ec2b985e08ad307eca6e43a9a39206421a4ccfb1d7e38bc13a8d3c814f00c40bd80a68617165c6108fda861304ac1d98723063e0d749a042fb8c7245e217cd1e319d605fc68e41ab83e6324a0d3c5490a96551a0adc72d0662214c3e893d30f9d048e19382bb0d461b4c3938697290e1ecc42a886705f60be436186ef006e162c09187c323ea0d2c1a481a702b617c413b83a90ca2047c3a4876c82471a5c369872705760c9ca4388670dde1824378851d0d462154361858b0b961ecc17d939709de0be418587b710a60bf43dc83091f7e482c11285af024206ac09183a90c5e19442f684f7266a3f5c2b48663867a40aa2b4c1f1006e2e044da8b750cc61c248389235092a2df433d85230ad21dae3b5811e8cc718243315335aa9a4cd419f81e70295553657e8ae10e7a198a3dbc32705761edaa43c7b50f7e521aaa5cfc701ce547aaa4c52503a6486aaa3c5bb07ed50b60b7942c902f00f440b5545873246b28a3d1470de1550e55884911429550627f952eaa7f) (ReplayFast.packedGroup 6 0x3bc07b801b2b0e269c09189b7090203bc07b801b11b20f8c1f08021229226bc4e2812328ae26da091c0ef01b606145c88122830b1904938412381de03dc00d83a5124a0f8446c89c5071e561c4d385710afe0f7c0cd402181ee03bc00d88d9138a0e3cac389a70ae200842bf83df07c20e7c0918185124a09b4886819b937618b43088f8d1f2211ac7cc41858d4a03ba091c0ef01ee006c4c389c511b2561c4d380210afe0f741f089b70eea121c4dd910d04da18a49fb401b8b0600940919195059a036c00d857107ba15e41f187bb0d3a061410d936b056a1c2c2b093770512066c0a284c8830b036c88d947922be1c2c14491128247048c8b4833d00ea3d541254123830a444c06d82b5024607a400d857904360ce43dd834f0791061606d81e90e160f3c0c293870e164ddc0f4813902090616385937701b60ed400d8579055e4e941598bd90f75048e0f480210afe0e8c1369557079d03de89180ef81de3edc07b81230a7606122c3cd851b2106862f781aa830b06840c288f3119223ac2c1857111de178434e85d30d2e3cf20c2c33d030a0684475958711ba122c28e88f307a2239c1f181e5208a0f2438488ef06d20c9c9f084ef09e641c447041a185fa226c0d091691191068639e86410afe077c0d08fe525c254542c3823d0cd1226e39e801b0afe15e410f821b226e006c2bc821f04364024a8881852b0e237447384892a22239c0d991ad06d24b8419081c10a3a23bc44d93e111e5226e1ef83e309de13cc27388e083931cbc0e4412381ee03bc0918fb68393034c24586350ba6416a091c1850a3a0ed42c1801b0ae200842bf85790246226c452818f072a0e6413688a11bb618b4320951521ce14d48c381c90dc208f480d88ad862e086a452c8a511420ce42c1857113060e3419e869d12fe23ec34b81ff1c5922968ca8fcb034222b4452833912f522b619c8976914b416440e884d0672260c4b1897f0da60ddc83d48a18672247244dc1df0ae215fc970955f0c5a160c01280210afe41e40c7839504da0b346ed87bb1239048eac38583004a237446981e5104a0ce497088c911d6122c0919195059a1eea091c8eb11e615c42bf88cd0c5a07fc3088e4681ef03bc7db80f7232a0614ac3812301a6276c4c5889b1b52275a091d58701ee46540c2851d0246226e28e8583004a0b343dd896b12fe260c4b187270d2e1b4c1be86f110de208c298853712e64cac4bb47bb83ca0ce409595690635048eac387bb232a006c2bc83e107c60bf41d5812302a605640ab89931346262c28d86cd0e0e1c4c4cf911b21660e3c39386a320f60c9c34b821b10da219c158885910520a2c36186350b9642ec4cd47bb87be0f8c29e85410a86273c4e484fd12cd048e17e9195039e561c00d85791136209c43087bb0242049445a81231142086c4564123914a0df409189fb1ea2275a45ac3df07c6268c4cf898f064e1a8c9cb84ef09cd1eee2c185710d3a21841d581ad0f761f1c45a89a3133e0c9c351939709de2c7245acc6314160c9c9cc489b87560bf48ca81cf2b0e006c2bc877d0242049444d821b115a22d44c78da913c922d61ef83e309f6139a456c01b0ae215e4009891700ee1794a5848a5824a04848318369114a263c09189e4914b0f7c1f184fd09cd226e450889b07be0f8c8ab911b114a277a450c3df07c6279c452911a91370f7c1f191692236317c38484ed0eea263a07bc185039e561c2c185710afe15e41ef83e301ee24a44a0854301a6226c412891d0756455c49a8489225a206c45087530242049488d892d114b1c2427648a187c20f8c0ac815712624524490489b830a561c07b892901a625040e785830ae215fc2bc88f7113623dcac3892901a6073c244912d10423fc403480f4913724d4a8889390c6a1ca47bb40f782ea008400980cb030a561c07b9511113622844d589069143027c0ba80210026032c00d80771142318404f8069247e245a450d5931201226e8b480f7830a027c0ba80210026032c0e7851d2b0e15c42bf862d113603dc696861113b6034c24580f31fe2208482c915713fd03de04f817507c20f8c4e98a07072222844f7914901ee48fc4fb48a1839e05640c3904d103a4cac8ab89f6913706140ba80210026032c2b8857f0c5a027c44d8cf31a5a18440ff8916913726ac48548938eee4cb212ac977179a277a07bc73f03da03da0c2c1850a6e22e20c2c255117a061439e900a830b095445e873d181e00842bf818504da439c0d980f6830b061440e8c0f1126561c45688c5090244b20c2cc0f1126226c1c583e307c2452445a81590042004c06581d30a3a413442681852652231439586d10de61bc430482831bce0b8c6ed834f1bc5095612a88c0912f184494b4255a022229439a851d181e224c0e99587115a121c2aa881d109a413440d86350a860a6c1e990b5112e209445082551189404639a851d181e224c0e99587115a121c2aa88230c6a150c80890b5112e2094a4388a0a16b174c960501187c60f848a49164981f561c45685430a3a0f841f1901111420eac46087310d4642d445e8635090e44c440d88290d9a303c8b2c8b50da22312898c73109ee154285ac73d1fca42d489888c4a26f06847f29514a02323041ef83e3179a22c435084f30e62209444b9587115a0ccc6b188bd090e174c8088550a263)))) (q (q (q (ReplayFast.packedGroup 6 0x47ac45ad57710e91db6320876c916316742c78df6911b36046fc82df1db121de79587f79aee1eee17b8dee8f6f00fc03b47a58e5a4bbc1dd46df9fbe3bfa2dac5b503551b3e48a80691185130e227844b09850be617c90a88d9334dc7ca817d1b411b060e981d1039e29422e7c1fd03f61b7c1b345cd83a2073c4534583913e229c46188a3253a22ba2bcc1c1029515c639b90fc8ac3075c2a9c493233903be39c80ee8aa30d6c1664541851238021f1c62905250f860698489219a50621efccfb19190f762da810b03550f4e395855285bb150c475419b80ea534a07bc5d7065a51ba077d2d7276900961ca807e80373a646f282771dd9004e0098a0b0b0615c434e80f701de0c841938983004a250400d89ff09fe21da00dc0130b0615c434e8a0b01ee03bc199891722d2281c19083b70036257c4648185118a01d42bc824a830b075c3db40ef963a22d44f386a111920f741f184ff13fe1cc407781850d9224b442f41858bae174448b9169140d03de1ee83e301ee13241988733116a279c35088c907ba0f7c27f89ff03b203bc9bc93b518ca4dbc40f82f505ba175c3dc920b122e260c19d8d951b2d03be490848d140d004e2c185710d3a23244668877033622d427f801301de06144f286a90aa225fc2e789f10a3e0f4c07b83832131061645a86a10d4625bc0c28541104e1f5c12a80f707a70ce4012425587060cc43ec418587be0f8424784811162517c47d40ef919a066c45a887709fe004c39585830ae21a74077869704aa217c42b8823109a15041e9848f11920f741ef8185215624c21e9c72b07ba0f7c1f0945f01824fdc22f86090c52147429d9441154903be0cd88b5119221dc27f80130e5627942a880ef0c7203543fb40ef833622d443b84ff002615442c185710d3a1b0441088451fe222343dd872b0a7a0f4c4eb8901118215840eb85cd01de280a2e7c3e107c64524ac5899f0eea23ba2e6d04f075a18dc830928d254620a494f80f317c217c42e785cd0d9e1e922a8c3df07c2123c2a846c18e5623241ef83e10d811546240855111811eee466819b116a232443b84ff00261cac2c185710d3a0f7c1f0881b10aa0954360d273118215042408551a8be275a2a0c72b11920f741f1855084ab232434b93970d820c84198832701ee079497088f3004b160c01287ba80270eb446489fb13be095439386970a82004c4708855272e1b0419883330ba203dc483916913ed004e4fd829b1192004c1ef88d30c7227dc4e793532a0e152c45c81bb0366071ca3a80f70af245a4856890721de52c2470c3e107c620a494f86d111c1066e46688770b0615c434e83dd07be22d427f819b12261a5c494893181ee15e46d7492d90461546a11855092531a5c39388c9070624a4ac3894f12aa509492f4929919224a412a89df139e4e5c42f8861101a1f5ca48819f254124a61c188c907ba0f840ec937b02b61474ac149139192256c4fd958700363ee44eb419b8b060094190892912b6006c19783231226066c4bf49298642160c0128331064e006c07b89450f771eec86b928491ef3a646f282751a3523362b885830d3a0f741f18929071e0e3447b88cc925324a407b857907ba0f7c7e845798ae215e42f291690bbd24a62c185710d3a24a4496853107ba0f8c265492d8b0615c434e83dd07c6508c464909913f627ac12a83310d2e22f49e4939692530f741f184ff0a6e130a492c0db2171248624080ef13b5247603a909e921718e4a1048b589f622d212ac3df07c61a8435182548ac323044eb80d10ac124061ef83e128bd23ee1ef83e312d62f344e448f78a76132a479c5d112f523ae31c92de91930f8c27788c907ba130c2c185710d391a9e31a86a6919314dc464944e91cf06e40a548e193d645244cb48dd85320a541c9826e91b31cdc32d48d38c6a18dc4e7958712a9232627788b4917b1b4439686f0916b0f7c1f18966914b22946f948a9a96a37ca452cea504ea349a0dfc1bf0e4522861418e268fd337cc1108e6a886f1fa421b407f82ca0d7a025c07f00951f862ce87e084130b2c17e820891370bcc1788db890ef160c2b883dd07c61a7426446ed8a76130a352c72b10ed15fe0168597184208022b0d58712b514be2da92bc833708348f68c7304b20b320c2c51d0a4a147c7e141238c12522a07bc9c501ee066c2b089b7030a236428e851f2b3503de07b86090ac226dc1ee83e10a5e22a409184608a5f124c24489bb01de269a0cdc18511b214ec07b86090ac226dc395801b1296535c04c8123115203440eb923b0aa9048e0c280bf11b103de2b089b7030a23640cd801b12960eb409180f70afe485c4d7851f0d4a14bc4e046a58e5614f41ee83e3105a20a441188670aa21bb42778691098503de07b89bb0ac226dc077943c81ef03dc2bfc1850a76236207bc64f0ac226dc0c288d9242e26bc28f86a501ee061446c8561136e485c4d7851f03ba1cac0cd85710afe0f741f080bf08ca18b483f9597130e15441bb90d281ef0f7c1f0848701ed1a9600d894b0c6e22a42f0c1d7092643aa2b0d58d030b0614aa089b683370f841f186d32b11061609189c10e4e14bc00d894b075a0f841f1853d03a61494acb85531036208c416929f2b11048e00d894b07be0f84317863908ee269a07bd45f134d03be1ef83e12b09008606082908037) (ReplayFast.packedGroup 6 0x27d4317c271003e00448d785e3819624822c1c2710ae6160432786110c5a3bf22b4c09911e511be7288e1888db174c32d43db87b60ddc1c6891e87b724fc1b989a0874f07e4a58434789a222ba13dc0c928a102f605e86f704f61bec49c87370912252445d427b8dee178c05e827b03fa07e40fd86fb25323f3c15788950e3218bc3858713117606ec0e0923106ce446c45181fb114e07641a3889906da3a846f7827721010d1e45381d9113e0d1c46185830646441c9bc851f09de48d4459434786d224044a1427b8bc602f40fe81f903f64a6415787190e2606ec918836704f623f447c82bb1da10d0e3168dda84f702f413d92990e3248c43858343223625921a1c0bd253207e40fd8fcf04f61bdc1a189b903fa1c4c15781bb06ce26141a383211e9e26fa1a3c1fb03f24a64389871d0e163f3c1da857329da4b9a1a1d3a5253109ee37b81d701d614f405e86f903f207ec39c827b074e0d0c4a091110ad24a6415787190c5e0334918834712d10d0e13d81fd03f63b441a18ea0874f1cdc4a483a706e228121d3c0d303ae07e40fd9299055e1c643178713037607049188979074e0cac50043a78e720e9c3ec910726f21f5428e84ef0ff611bc23683ed086213ac28c89e113da1aa409283da84f702f437b827b03fa07e40fd92991f9e0abc389942f13311cde37c81f903f63f3c4e8427b8e72075c37c827b221644442b489890b9e272c28f89d88ad314748b8427b8df207ec1b48569131209ec48f947d0526026430491d484f707ec39b91d504f60a046ef473783f609e413f8dde8def1bdc05e86f9139a178c482894913ea18d42a181fd03f207ec37d9299055e22dc49c87190e161c4c06681bb24620d9c4ba8995068e446c4d94347875607f40fc81fb0e6e07547688ea11cd20d141a383010606419a4a4c1f903f63f3a2f1c0bd03f207ec7e785e2919f55c48c288ce8bc702f437c86fb1292178c49c88bb091227422f1c5730af6087c0fc85e3297d252605e86fb043e1bdc0fc89f5127217b4a5f494781a6445249cc6f7017a1be44a38939116d251e37b80bd0df2124c24589cc928b381470a82d51ab9250e45388a306de22424a0d15d221624e624388aa92633a0c7be82251c3d24b60fe81fb268d24661b8891e922f248c4e1837b130915a60fe81fb06be0d840dd87130ad1233e45985cf114522761b894d48df3039c32585688def02f494c81fb03f20abc0d9870b21d91a9e69182751bdd02f637c80bd0dee1a9c4a885cf07391a9e44e895d0d4e02f448c85730b0215ec0fd88cf0a3e254c85289570c5a25642ef86110ba2343a467c95d0dee2524396891712722b6c3ea87cb113a1a9c8c28609119e251c483c165197d233e4ae86d1113a1a9c8a084310a76118a44ec0bd0dee2524467891712ba1be41d085cf12a2148c49c889d0c12461244ec0bd12321a9c0fd8dda8d4f24e437c80bd0dee1a9c48385cf07411a9e05e89190dee252405f889d1262026449c891712ba241c396950b0faa1d9c353895323ae25344a0892d2161250605e891903fa255c308888c8d4f24e448b80bd12321bdc4a490a5267a255c4a686110d4d24e637b894903b207444a99177119d241e4ae89510dee252404c8917017a2464483861112ae24e497b88ce9273254437b8949122e02fc852889d12a6147c49ac48f2215241e37b89490e5a026448b8c87119e461428f89069263026437c8917017a1bdc4a4860912ba1cb449888cf074207442e78c8712a124c637b894912ba1cb42b98581017a18b42298099122e02fc852889d12a653543ea876723ae253431f8793125b0334247915292533ad469b46f9922e02f448c81fb12421be4755492183f6493a37cc917017a15cc2c086f90c59245e05e89190dee0dfc4a446f98df2233c85280bf12a622742478ef48df302f400f801102ea032c22d929312ba254c2928ef8817b07ec37c80bd07c5214e0fd82930522182404c8c86817b02f442948f38c125142429c95d119e1bdc1cf89210b9e254205ec6f9017a42944a940bd817a1474479895c817b23bc4a386f912020da44ae8853113a02f4a3f48538da61bdc4a481d510a61f3c4268916922707f47d28e2905c23d3237cc8fb0dee25244ae86f9119e07441c488530faa1f343bc87bf124225442e78947073e47d448982e31199248637b894903a2214c3e7884d0712148c3688917a0f62562489c6f712920e240e8815703060264a3e46f98df21bdc4a4833112b11be606489130f9e21344ae88ef128e1b4c37b894906e2255c39b94510c121be4377491392ba1bdc4a488ef128e0dc43ec8907a2ee254a480c0c928f923ee2c285730d3923ce28f895102ce44a2429c6f712920e0c0fe81f910a60c841918c73128523be0fe81fb072e01fa475c09928a11bde0fe81f90dee55cc4a148e18e52184437746f792b21bdc4a38da912b900860fd802091a70bb470448978e52225a37bc1fd03f6009446785850ae61bdc4ae838f0df21a74466c1fd1b2238b237bc6f7232e254a37bc95d0dee1be634b89588def25740fe81fb004a233c2e789510da20da4aa484f712b1173e0b885ce815b004c0f186f700da471405691de8def004c08090b901b202b237ac6f70df21bd2464c2c106cd029639880a4918b16f411f908e8c070d8c1af86032631230606e81049173)) (q (ReplayFast.packedGroup 6 0x2664065834b88a2553214fc15300fe06b40108025017a07ec1af834b004a00840d6807f02a60d7c05e81fb053e26141b8c24f1d6e0c06180845b06050d7e05e88d711c62354368824f249a057c88c87c70f8a1efc47487cb0f5a1f3428591ab060a10c4aa688da869726b44c8872d049e3f8c57982831bb10a7e0ac807f035a00840fd872d03a20d2c8ed415380fe06b401081fd03f6173c1af88cd02ca0a7c0a9897111a2074429192f706973ae48c24153874e07f40fd83610e0e0d7c0b285cf035a054c28e90f706570dc4292834a82a707f40fd835f02ca00841808099053e06b4396815306c21b3403f91db06560eee3048eaa86571cb437988710fae0eec19588ec874f00840fe81fb06be059403f8271003e00442f1437191c6147c472434b8a4627a214fc301053e0c0e38e8020853f07f40fd835f02ca026401288d7035a173c4d68523119a25940d7815306c21c1c366807f017a0eb40fc845b0abe3d3475b8e8713660c0c14f872b0ef50c0603f8921004101fe0d6802104e200940fe81fb070e0e4448b807f11ad06b6010802503fa07ec4e181ad06da0e144d0807f11e106b601080bd0b0a07f42b981fb035a26841278eaf1bb20b8434e8ebc835b07ec74d81ad064200944e180bd03fa07ec1af816511e207441dc87cd0b9e27cc29f88cd13020d8436683ad03f2282439986a310520a7c73241ad804202f401289c303fa07ec180824f1342173c1af88cd02ca27cc0a9898111e214fc0e88323035a1f541dc430183fa07e40fd8e5f1d5e3ac417f8c7313010a7636686d10da64ea214bc36b052d06b605e83ad03fa07e40fd83231e8239dc7588301053a06b21a2c7cd209e1f541d680d103aa216c18381ac860b1cb4a6a919b1121094e1a5825306990a5e19193d2804300940fe81fb052e008449f830511e60e241af816511950c162c285730689008614b8021060a4b9c0fd82930ae615ec31485de860b16142b98305120223c41c08345868a1a7477f4305a8fa0324182434583fa3f7a182c32107060d140e8872d10a607ec149947d03fa3f7c9dd87cf109a07443968609255a0c143774345870616142b9869d0b0623b2182c09903fa07ec36686d306c226544c880c10c524cf4451899923c6262214bc297004a270c2c28573137e1a742c14297804a248c1d380251246270c477838f11ad008601282970042270c491898506ee51f401288ff01820d12010c371004202f41828297004a16140fe85730b0207e42bd81fb127e247c479872d1cca30346f38e9b040a0a7c110891b0776382c3e6892b253e18be350893c86e30c1414b802506e224fc48f889911e61cb40ea94d5181a18ba1b8c02528fa0d14064934e868b00640fc80111cca379c111807719410c1614b80bd075a07f40fc81fb122a23d447e83710e5a008444a8e65181a3a6c76580d103aa227414f83450faa1f340d6929f02420c1434f831f11f123ce48c89228f4b059c29991268c5f1f543e680bd075a07f40fc81fb1cca3a6c7658205053e0a741a2891b253e06b434f942a87b7268428f899086e324541b888fc874f24049a74297852e2454466898103fa07ec1af816511e202f41028025138607e41c08e64852f07f40fd835f02ca009414b83a70706235a1d3c38f052f009405e8297074e08141ed88f4852f07f40fd835f02ca0d8436688cd0b9e259448d897111a207442918296874f07e46e281fd1ce607ec1af816506c21b3446685cf004a0e9c1ed8325067e39da1edc1fd03f60d7c0b285cf11fe240c463872d03a2214a14bd2f7052e46221d3c92311ea24bc46583290a460b843d2402583fa07ec012802128f223cc47a83db06c21c1c1d343db804a008447980bd0c5e51e447a820503fa07e448f83db057639ca317c5730b0200948e580210c5a1be431748f38ae6160401291cb004218b438e48cd83fa07e40fd836106be1c449e54737927636a448f471d83f63aaa317c1fb1d56246a012d4790049160e34b8efe87c71be446842978c12026414b4025804a0f8c2c285730df217b434e8583122a243c34b871d1199160e2b985850d3a07f42c18a0929c228122c1c0bd03fa07e441594c10d2e3614317897c804b418c2c180bd0ae616040fd80250c5a3aac47a893f113224dc39581d70926410482c912d24f21474465892f03be059c0ca46f983fa07e4ab9462f840a37121d3c0bd0b0a07f42b981f9127e07941e6893b0d3a0ce434b891b040a39d474582d91ba5009601283a70c5e01a447a462f8e6e00941d380690df218ba1d3c011003201dc2b9857b112a17941d34025a0c6160c39b872b0022006403b81fd003e07ec49c88f3004a032c62e894306be06bc8d6494391aa027c4514939817a16142b985810af6226406881d7091e03d47f8882124e613dc49e402583fa07ec0128011003201dc47990e911f923ce05e81fb06f6093c64c47378022006403b80bd20c6160c0fe81fb118624fc367848f0e6e00944d0824f19351cde49f88c3003e07ec00880cb11e2027c62e425384a619d237cc1fd03f623d41c8837b0df11c760fe81fb06ee0e3c37cc8fd004a231a2c1c9fd0b0607f40fd8377071e265401288e48b0724140fc858312660f8c4fa86f913f217b42e98e888df3241405e81fd03f20814ab989748def088c65043e383f60f8a2c1c9fd0b06) (ReplayFast.packedGroup 6 0x1454451849d068e4a7a1a2c345138627f44ec80bd00420da488887d50ece20443fd866f16d10d1605e81fd03f20d1432681d70e561bcc4d289651c160dc44d446f38e5600841b480bd2222442c8aa87d50f9a147c04c87670ff6413c40886f300ce02f40fc91b520ee46ac86e92b50fe21d54823852e8c9b00841b480bd03fa07e44d989cd12ea1cb470594d513ba1f543fd83ef20ed0d160108369017a0eb432689b3139a1cb42a1863922aa53543ea87cd0f9e1fec827884d236a46ac39b8995072e24b42e789330d9a27a413e8829245a141c1a24737a53e1a8c4fc464d817a00841b4872b0c9a2da4888910b22aa1f5428f80990ece1fec408866f0de71e944e5466f882241da326c1d700420da405e89a50c9a26141cb85cf124626b493c9261103620848278ff1235609f48eb464d868200841ce827b8c5209ea16ec93f0e6e246a0f6c1a1117607b447480bd13a218e42a189f500420eb4502872b05ba26e41cc8395126e2664369824f23561ebc3d688230ff61c14a0c932b20ee1a7c26884ef13da0fb492e89e085bb27d4502872b00420da405e910b22aa147c04c87a513d907b645d81a113ea2744502802106d248fc292809f221624dc4dc83930eea26620d0c01f017a0a6c00c80e922ee438432689d1140a22ec47481cf017a15141d685850046007c2c081a1075e07b439f866f13321b4c0ab952102e61b840e5872302421a7c16e872714010af60ab81cf0a8602f4068802106d20eb40f780f30efe1d843b1904f0f7e1fcc82691ab21ba47d48da94290306094402682bd0a460474378c7470fd64ad2337c1cf004202f42e7839313da24dc0ac8523013e54343bb91988343281445d88e9039e02f431c8543111600841b483ad073e26e42e7872d060a27b48aa87d50f9a1f3c3688523013602743bc87cb0ff6413c42688290de21bcc05c8879225e41dc86e85b30cde06824d1c09928fd267e12388f49337413c13e91aa932f45dc45b4993890a27424c7d0f11145262e8788994930f06f40da94f693071a240a4498180c236f22b8c33103aa15c24bfc1dd017e14ec4bdc921032525de04a860504d525ce101908d0b7a4d6a4b8c0e5004d25be1b381cb054e430a4b5cfc708f6547a4b1c0590f6d257e0ac81d323b9257624981d7219d1ab6272921f0d5a0b2a4adc57b0ae617924acc065004d2016402883880d7165c03542fb96da2d2c5a882fb16e9255e5598a93154e2aac39c81d906e12556a06951f1fa5254e29684f90aba06c491a45bf8b7e53ba4a8c38d20f5253e25386830231253629d8167077e10ec062845e92970cc4a4092a08027004cab34949802655aa4a1c0132431205e00988168daf004c36b493d8026548a49dc01328590ea600983a89273004ca6f49218026472248cc013192120be009882e8c87004c321491780264802489c0131ebd242e00991c49207004c93f425b8026096a480c013250123f6009925691e7004c83a48ef8026496246cc013203d233600992049193004c6664873802621ca097c013025d1a260098fee8267004c09940278026009a2c4c0130b111436344850d095921c6372856290cf219c43881f91ac9219e47d81fd10ce338c112889d9d7e378a44bc2df1dad21c66a882251afd219e0fe81f910a6374c16f8e7490a707f40fc82f71b8120ae0fe81f918e625923e2c031201d1dee3bd84f709e2278a3bdc9f909ea277238ec7130cd11bd668482251a6506fe0de81be8ddf4d4465f450b83a6142a1edc56f07b51af60ea83c08d4f18dc46c40f78d4603da32ac3691055178e1c492f6874f4e1c1d345c1a69a00822c1c169119115865db8be48a9f1cf4819454186724cd229fc531280d14e60448540857f004c14d80bd215d07de0fb82be8a171cac7ae44d58b0a50fa1edc57728690efe2988f5287770c8435e43a78bfe40a21bac73327dd0dc6278890a86d70a249d741f583ea4ae21afc3ab24710c0e1b5837486031704670422787be36fc6f2822719090a7ea548dee835b1a9c7504197888e118a0a9c0dd0f2501fe686827319e5009639a85608043007c008802104e201fc0cb85e3032e0a7c28e815300fe06b40108025017a0c049498303049e261446a8999133a074431b86110ba21952181c5730b020084138862d032e054c03f81ad004a07ec75d8611133223a44dc918f2492466a180c197053e054c0d68021017a0c0446a85251329065e05e8021032e0c0612781fb00fe3a6a0cbc021004a054c4c281ad0e5a0a7c28e807f04e215cc2c083030c5a42944ca83bf07b61f443ea816710121d9c0cb88a31242147405e81fd03f20264229915523ae145428c854f131212743888713216211dc4c681c109aa0c7c0928960853f00840fd83bb004a054c1808985053e01fc0d68ef90a7214d44ca899103b24612180c07f004202f40fd8370853f054c03f8021017a07ec14f91b911a90a7e14f815300fe06b40108025017a0c044c2824f02ae46443e387c50f7e1de43d688672a1a225c45389b9220246ac4d24301853e01fc0d68021017a466c3e687cf209e1efc3d3919106be0c0413b85311c510c060d6919b0f9e2134180807f035a1bd4348891286bf0a7c0a9807f004209c405e85730b0207ec75b91ab13120d7c75d82870c5a44044a1435f82a606b40108271003e07ec008861119f2))) (q (q (ReplayFast.packedGroup 6 0x3d40798029220a01f421c415d8042236c4d28399124d047605e804f009a00841b48b6922221f543e98767108a204421386a6809b02f4027863700420da408e80d102ba01344d989fd29b24a6c304861101325144499404d82ba02f408e80d1009e013431b802106d245dc46b88f129b24a6c304861101325144465415d809a013c01080bd030e05744ec88db07320e5449390f11311061e01080bd13fa23941cc8395131624ca0aec04f023a01348bb80bd01a218dc01088f102ba0e4c46a81870fe620fc9e088ec830f07f40fc90f911be382c4688da911d905763278573003e16040fd801101960d0c465411d809a265c44840d5804202f41cc8395131e2262026c0bd009e18dc026811d1156228c461872901aa055e37c889f1b5222fa06ac157017a03542a1802106d207f40fc85cd114e2b6c3ea87cd257e413c94f8121054a1a7c183831f113d0476026811d02ea0e8c010409b817a034431b802106d2026a08ec04f009a04740ae9197139905760e7815d13fa455c48a864f03f217b450490cb039105762a181cf017a18dc1d681fd03f21ca40ae818702ae1b4c8ab8889057a0264a2886090f5253fc2f488490d3e4afc0908307063e25d20d0cd831ad60b846a84187a2ae26520aec64f0246465c48241238bda219a08ec04d02ea046e1cf8020813753642b4929a809b013c0108369009a230c04d8393138645644ec409b809a24fc027804d118602f4068802106d2027c94d89fd232e270a026c04f0b9e05d405e8637004201341d2809b01a2480c8cb893281371ca40108369017a22cc44c86d10a461844420886a809b013c39485cf068202f431b802106d20eb413883930b9a013445588b3114e150c06a81590da2148c8c28adb108e183c3ea87cd0f961fec827882921aa41dc8d585b1023501362e7802106d2013429189ad22b2272a026c0bd01a21ca42e783410c6e026c4d98885134a26b414e8543108e10cc29b804d266e0fb493e83ef1351046e33981f4809b056405e80d100420da41d681ef0fea1ff43fc904d101e21343d8877d0e0a02e40c390d520f60a9402685b3060e027433984d30d55026e05e80d10e5218dc010836903de536494d94d50c16026c04e87d50f9a1de43b387fb209e02e44089061054a011c83987a30e9e0f5c99b8886809f00841b481a102ba013c08e81230236265447285cf0726073c4f489b313fa1b44326832b23121824151411b84e202f4068802106d2075c0d181ab02360e4c4c489a10c7214948968fb31036207482787f3209a46d405c923f21ba026c04e8883017a07bc028874f0f4641a48d5411b83ae14f405e80d100420da41d68885134a261431c85cf135a270c0ac8521225a1cac14e811b24c106ae01083692216149429081aa834700841b488d50b9e0e4c47888d70656442a091c11d009e05740d080bd024624cc4ca88e5013e173c0e7919913d227f43b1815906560676826950c8247007c0ae801101960474027802106d207ec0eb819d119623542e788e311e2048c930419d83ae02f40ce81a3013e46647f88821225a06ae4d085cf13e5068e48f85cf125d06760eb853d017a03440108369075a0564290819d124e220431c893f225a1cac93086d102373ecc403881b12be363c2f788290d32046a0cec1d700420da405e809f1126466208ec04f02ba06840108369017a0eb444888ab10fa22dc45181d30a86035431c85cf1166056429081831132230c896872b24c21b447d988071036257c6c786130c1a20a408dc69510a610cc08e811b0b6206aa0c1c5cf116614840ac802106d20e4c45388c30e72441c40382ef1b1d013e0ae81a1009e22440d188b6809f06740ae81ed00420da405e83ad03de0344150853d03ae0aec3149451013203cc3b087631fe2413c3f9904d104207dc0ab912d265a1d4c0c189d9111e047408d91b520ee46ac02782510de107de1db80bd11b607dca8283e2857705749858020854702f4068802106d20c8c1dc87d50ece23ac07942a1834207b40ce89cd02ba239444489fd13460af20fbc8d722d2231a0d1c775118506760ae802106820e8a0aec1ed0342008405e834507320e540ae88c3127e26844ec89fd049e075c8d587af0ece405c8b486ce82bb00841a283950732068400f80bd053600640748369033a05744e68933132a093c8d587ab0f824f6c15d86f912e9057601083950732077c1d781fd03f205744c481f7131a382c4b082a103461a8c4ce42a18da226440b3883083ef00841ca839902ba262439580bd03ae0dc20d1c0bd0c721cac0eb853d075a20a4416881b0ec20d1a0aec72b03ae02f4068802106d21b4c16e8927049e18bc4e384f10aae207c40d88211012413c3df8ff105460a841a693db01e603d438181a302be0574014804703ee135a317c1fd03f2382c4b48da913a90b76369872b0a7a02f41d681fd03f218e437987af105a46ac127862f1256382c16e462f8b0a15cc2c0857b0c5d1bce05e872b03ae208c3b383478ff650643379016833b00841b480bd075a07f40fc88ab116e226445185430c721cac369824f23561ebc3d587ad10461fec3e0870520ee4f6c8be82bb033a227c2ab8e0b068d0d160f681a100420da405e8345115622dc45385430c721ce45b4911122161f543e6851d0ff646d483b84311186147c45981670b9e) (ReplayFast.packedGroup 6 0x46008801f0c7e0064023895b0cd1011e00c801f11f607f40fc87090e7a492c04d401991f6011c06a88fb009a22fc00c89f9091e055a026c01f22d2048c02686a30236229c00c88b703b213dc4a588c28033007c47d81fd003215ec0f3928909fa05141fe941a8237048c026801f22d2011c008863f11f6057408d82410cca19a4314812082bb45a40fc8067048e172c351946f030e26cc39d815d0309061e2e5802106d20754a38842302ad06160108369138627f40ea947103ce13bc944415d80420da434b87270d86215c430884d0fae1af44d9829d03ce157c28e907a824707f40fc833b18e50136023801f11f6227c8b480bd01a225f40fc89650e660134091824700ce04fc0a291152512123c4ba412380420da42e581232a6255e44ba412380420da439994d50faa208c0ea84ef24ee516427e8974808f007c0fe81f9064245a46398123008e0cc44b2412385fa0c9c02341218e0e1702023c97d064626fa00fc01f117622fc47d81fd0cf6519a00fc1fd03f2007c023897d18e60cec091890e809b0354198882a808f01340108369017a07f40fc804718e60c8419d85ed10ce23fc48481d5077218dc3e9884509224f02023c04d11f6011c04d404d803e02f437c89790c6e01344ba81d7274d013637c81f922ae17b447c94db2961007e02688fb017a07f400f82050242035419e890f0bda05740c1cdfb1bc60b8c6a8415d8242035419e81fd02ba0b8466b8f3c82bb3b6c17b8d6a8243007c0fe812082af07f4647404d91f60bf405e801f040a013204dc33f15aa0352026c8fb003e011c04d84911211011e2bd85730bbe02f406888fb00420da414d81fd03f2091c85e806706420514671804d03aa0ee43ea876701ea54bc023412185fe3b6c1768de2813702f4068802106d2055c102896512f207540908637013646fc425929b04fa246a0abc0bd01a200841b488ff121207540908637013646fc425929b04fa23d200fc1fd03f2007a090c32f064623e208dc1fd18fd03560fe80839dde37941708ec88103032465f404f864e3d3a026c9bf0ba226e2024c1db11ce449a023c0471176123c4fa40478922123445b401f9cc236fc1708e708023007c02380111326007c008848f0022007c87084851399007e0248047117645a402488c3017a22ac008802103fa006400f858103f215ec44a81571146173c1c98447113207fc6f68dbf08d608146f5889f1c160ffa024c0471176013413d804d114e230c4558047117601240ec90a5116d012644c88a70e5a012445185cf125a22cc3838713009e147428f91e5116d013e453872d00420da456d87cf109a4a1c467404d914e230c455802106d202f444885cd009a22641d085cf060a22cc3e685230bc6266c8c2404d9156004402785370099013e44885cd114e230c02388bb003e1604314811b0b9e111c45986d10a460564027809908c5013e396802106d207f48ec914706421a44469404d890222da024c02106d202f4127905115b5011e0088491090622aa008c0bd009e013406a801103ae034439a86370ffa1fcc3b4881b107e03d4a7c84270cb50046027804701aa276402681d7017a1cd429e8637220a4cdc0088183009243ac87a85050a0e0572024c0bd01a201244ae8413265d012605e818503ae148428285070092475c0408ff110424f1a024c3d903ae02f406887350a7a18dc0108369075a020c64993c707c2162c40d90410052012482787bf10524b3412982a481070fb439a853d017a18dc1d681fd03f213bc207865b1ffe212441f869f09a24afc827812101060a920c2c43303ae034439a863720c245bc3d7904f10461d9c41f94f101ea4a8c32d80290b1640120c1c04d01aa075c02787350a7a02f40fd8185234e15542828507010202648a2815d89de0fb405e8637075a07f40fc87a90cb217a4424869f09a24afc0908083860e0c7c275896c810302f406887352386475a008c0d5009e011c4ec9105009a075c05e87350c6e02043d7884920c24a8c32d858b00224ad408e87ed234e20542958554802302f406886370f5e0a9499b805120c24414041873510924a8c32d858b07b2004408ec61b0fde4ad2008c175017a18dc39a88490cb6162c2e585f10f5e0a9429e83ad03fa007c0f7801104e209f413b80cb234633d443386770cea20b2040c0bd13b2075c068876701ea208c04094f881ab230c023c04f009a1cd429e80bd0c6e00841b483ad008e22ac06a894116d244440ec90810a3e1b8c27787d50f9a22cc41487fb0d3e41dc1f684d124ba22ba06ac0bd114e0354448912d10422114435889903061dd44514047809a075c0278735017a0474023855301a218dc32c88490ece03d43fd809921d6149487a864f0ae616040fd81870c5a376c05e866f02b9061e0eb8735017a011c06886370cb221243b380f50ff643ac29290f504e20574040c411266d011e02386110c1202f4292933b013203444ae80670c6e4be42e581d70e6a44b482081f928a2267a023c611017a18dc068873502ba061c89080bd01a218dc0eb81870f5e0a94830860b0c1e184439a853d03f2172c0d187fd0ed203d407980670456011c040824710fd068e99b8413266e075c39a840f07c102063e3802106d202f41d681ef005208ac96692af0da61d64416808104a5061e305861103ae208c3b387fb24f2)) (q (ReplayFast.packedGroup 6 0x15ec2ba81e3067e040c06b890105820e7c965826f0bc6226c77b4613875e1cf4170444385e20bcc6c14123807e1edc295857b12fe5374307852b0b724db4221852b0b7216f43db88750246179c7318ad48887051490e84c7027205142db87b70bce110c19f90310e7a199c314858715de07fc59b45879b1a0bdc16f8f5a888716f42bd81e3007e0ecc93d811712021702091c60f0a5616e42de857b0aee15d43db803f03c621d42f390a71cc6110c3448027029613bc27d84b1032e161c164811307624a0c0e5844701f2118c314826b11ee048c17c8a908247184c5948b231642048c59246139ece255c9e68b40832f0e7c1d292830c5203040cb4443815e477a088c4c70296044425681b90d12110c28c460f8a56168c85f460d8c1a0bac1698d8a8c1b366416f8f428c17110c28a427d99fa38e413e8ddc8bdb3aac59b45e982064d4408c89008bc7376c59b45cda81e052a2e0c10308ae02bc2638115004d16fe0b685b382d2009a2d8ca9709ee2a622a2c5a30b5a00fc2a245ad8c7e4ff22ced22f0a55163ea238485091e2ba22b4cfd11c8a52922b3d4952941157e0ed8903039603e40c9455788a655322a9c1b322d9152e1d9812b03950d869a48360885b1cc40eb8069085915260f180db0395151e11b8d4d20751516a9494308a7b14f42468483144e54a4574453d95fa28a4240952915d5110624e84408a5f098c0b69193200514ae2d185e48a0f167c98a4505869e21ea275c1e7025a51ca26bc2bf056d017e02f805b0395134e31f879308f64f7218bc5bd118a198447785890d5e07c218ac3af062e0c541db84d18122072a267c6d306fa552224dc0d30c6a3dda24bc1df02ca0e540c8443985164f62219c62921f510a60b681ca801300244b7409b8012026a202c00913010f8e00485be81ab002406a43e18012546a1ebc009238d0efe00493e88773002470643b7801255921ccc00918550dc60048d3c86bf0024324430980120c221a3c0092a2d0d16004944a86870024a8c432b801219f2183c0091b0d0c1600490ee85ff002466942e1801249ba15ec00923610aee0048b94822b002408a42ad801246ca152c00921090a8e00482ac84a700248464209801240d20f8c0090e45072e00481ca83df337ca5941c983ba50420e2c0092a324dc20dbc00913020fea0d5c057047e44d20d3c61f0ccd0116a1d833e80132f9c1518c29035601140048c1f097a526c0d38c11035700242608c1e834f01146118009183e12f41f28bed0836094a0bcc5a5057501160238045180d05de00e826c808b2f440bc817705c630e40048c1f097a01120bccbd105be0ae40048c1f02f2308c0e484bd17e2103c5e58427176505e615c81c90b421a740bc8009183e12f498f417984824d02004cbe700120bac5e8417797a20bac5f34079847e4272025cffb0ffe159a004c009181101160e281b702950026022800904061474025935b03de131a025c04b099a1684a87404b87d2543a022c1450012080c0228c2317ee104c004820317ee102c5e040458012011428e85490a8e152c11e85bd213a4d04a8e90a30b46132c256801d088e1172022c2030e421c54386897326b608f487f400997ce011461181a70012012c60884031829012e0048c11008a308c60e8145034e012c5fc84071769012e1528079183a12cc0228c23034e051401d859d27861f8c3b9817902ee012a0bcc179080e2f6c9868c4082f32ec49868bc282ef088c5dc404b8b3a4f0c3ed803b03e20c840238177080e012c16f8bb082ef2f6c16f8c3080971ffc3c783d9080e14bc5d88bc3021605dc0bc8503092e012c1af407980120a940228c230a8e152c03c820925fa06ac61e8c5718864c94203801d178a111c120951c83574bf415284b303563102104cc4b0966312203cc009092a01e40228c23028a069c00481ab18762efc20c8c3e835705140048c11080e2ee203cc51d0989002615284bf183a011461181a7054a12e425f81c50a8a15240db854702920904a8e85e7001206ac6208503093613d403c41ab983215142a48547099e140c0d5807989ee2e5a004c64f034e30542048bdd006e0f5c0f885470a96313c6238bfb02164c24225844d088e01446018c551a2201e400485970be220ec30b4045854a011425f82090842103c98f930f187d0826628842508160bfa022cbd1054a15242a582e1028a0b7c02282bd177a1a0c2098c3b07ee15ac34e40458b22425c11285ad0a92152c20293c3083e1f6c5df8bbb0f1e0fe43418045002e0822170c51d098a0b8497f841b17e10bfe1298bc485c32fb42a4854b187a30ec21392ed17790b7628f8a78857b2fac16f8c2e857717ec145862c83df12542a38549039241540f78bde854b30a45f382a385ee2f42150ca1b1426147c50a429d8ba2175453f427b8b1e4d5a129d30f1885094606986350c224172127c1d909e61a844a5422b88b2132a0fbd389085107d600a807683df316417b8bee839307243a58be283db076484041c997d230dc16f8bf2835715242a385031731068e580869715fd061e25d940a830b23cc4a1415d8d52380a0abc167077e0fac4a6412389e61a849cb885f101a4df4240819f1f610486a798ec68237187c312858881ab024409f8d4081370ebc39e9518809b1ab409884e6808f1684963401f813e48f200cc1670101) (ReplayFast.packedGroup 6 0x4b8432c420594b60c848158658839b0734091c07502450736256862f0de24d8caa08045064219f42d185cb007e019c00886f9014614ac2e0801700aa16dc30989430296073410246f9802218bc37895410de7011433e85a30bb645a432686588de3550452d84ed0245196632c848f24811b8e36b85128d7b0144022862f09764db435e82eb081237aa35ec2eb1be519de79582e31da118be022805105d637ba0e2c011025e0c740e285ed8e121c6433345b5824e0462287c4bb08c5071609581c4895b01141908051007e116422a844b0c5212b428785ed00ea01bc30d80490c5e12e42da466f836623322dac0110cde16d40a581af03664c5c08c8f4b004e0a2c04b45b58022070409581270d1220bc8c082c7051616d477a462f8a1e18ba337c663250a0a2c417462f80a2183c022461b897e183e17582ef1c9117b622a94dc8a1f12b431484ed80ea19ba0e2c31d0b72177a022c1c50cee090402284ad8c52179a022c6770482168c9a0869d038a19dc12085e70b4617942db884f0b724d04051867d00a618bc9b6805509da05142f6850f089a005c26384ad0cba0112287c13f0482118c00a85e52a3a179c2db84470cce1c3c152850f0c1d17b633b8241027e07140518017002a168c22a84570a6214ec2f285e70b6e199c38782a505d205ca184cef705ea3cca174c29506aa0a620e2d36d0cee0904051805509da19f4029862f002a0ba435e81452a820714260845508ae376c30d86d310ed071633b82410d7a04fcaa081450cfa028c029862f002a0ba49b6805509da00fc0e2845901960aec18488a90c2e296c2f686670e3e0a949c98eaa8bdb04fc38782a5272617b2184c14526da1b8a0e2c67704821af4aa081450cfa028c029862f002a0ba49b6805509da07140d686e2838b19dc120936d0146005433e80530c5e015427686bd028a5504378867704823b14aa08a5b0cc207142d180a300a619f409f8309067d0716120813f028a028c2d183af054a17949a0869d0b720712378c2e91bb61b8e30d86d3166e3c8a369d41f090a2cb230dc61b0d9f4f7c51a46bd8cee090409146ad8e2e1462355c2f71c611aa674f8f168d4f37d475382771e6d19de028867705ee379234cd30721124a0c81f92c30bbe06ec804469582fa165c000467d8b7a08fc29546778cee3b9233dd2691dd919de9b68ee11dde12fc2048ee68c0309c46ed860120f919d67ed8547906a21c221cc5fb087101462a3807500a235da337d54114b50146028866e8ce73544086c2ed1b0501462a68a5b0ce612fc25d8d831afa0144330867480a3151c9b686731ae608fc6b28051096235e425d8d7d1aa212fc6c1854d14b6176c00885a3034e162408686759b021b942d5410d979e1164225865f19d635d415e807d006604346b54673a48613dc6bd466f8a8e550452d91690a8e0904aa08d6d14b6176c008823f0b46193432cccdb24820c8c5ab464da5221c2435781a70b1119161768d6c8a8f168c2e580670146014c02b862f1aee048caa08a5b0c8a05142e086491ada163c2a394bb19b5192639e911e8c8b35dc6bd936d081235ca2cec7e91dcd069e31d81a689db168c2ce85e5096216e4276462fa012351415a461b946628c451a83ef09e23eea30bc2710c8a099c0d68459053d183e314829508c64b0c300d283260d178e17b8da08b8321d42dc85e48b6b0da4a2a8b6f1e95120e2418aa284fb09f42da8d3f04ea3b022dac2770506344a288c601088d07160de80a300aa014c9b6859d098e071428881be8613152c2f285b906110f063758562840b16ac2c7854719b616d45228205078116d65a78485147d0f0639683291d860f022a3c48f090228f45218a4d065208142a345ab8b562e4c2428a6c8b57123ca35446b8dae14621eec03124c50ba6a8e826a832f37cc6bd82df1da5048e03680a3832e12c405181230c1e14ac2bd85750f6e00fc0f182e907ba03e45f285c087bb040c23180d71202129422342e9807e065c091860f0a5615ec3db81e308b2040c48081170305065e0918df10146048c6fa8495014600fc3db852b0af625fc30785b90b7a16dc2bb857503c616ac1ee80f9015e009c26381450bce213c33381970e1e11ac08982e88b5716ac091845919e516ae051803f092a048c3db852b0af625fc30785b90b7a15dc2ba81e301320f74225810301ae036c4808109098e05142f388751cc618a46f6804b032e09ac03e875915aa02646aa8e0f11ee029a1eec49507ba118a235c1cb0276131a1eec1e3281e040c9a880d71202111c08c84c725060b240a2887483e721ec32e90548147048c01f87b70a5615ec4bf860f0b7a16ac075936d08aa12d422b84bb0892178c30d80a304e207cc71d827d05ea388c1d1834f1b1107ce0f983dd1ca6102472343dd82160f642f7846b0812392467f83dd1b9111ae2f7810b07b2372c6808e5507bb01f401886710b2616d20f9ce430812392a051c3dd07b238ec67e8e391c6a371c33885930062028c2f781f30f050f761ec846b1c9233fc7238e431b9219c42c9807d006217bc1ee446b88d6102430b461b9c7e38f42048e328c2f34043e28e528bc735746af84091ab11736140818784fe3522091c03f0f6e14ac2bd897f0c1e16e40f1812308aa12d422b85370976061c2e685b70af6078c09c85e70bd2213c2de85e7214e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35ba44ec89d190a37ac2068dee913b0a046598f29081a3c5a44dc1e30acd226679882811be514462a493dc825f04bc288489597fa09cc5f2438b86fe0e2c1c68aa080ff493c03f827f04f23752448c89104fe224e6fb84211be5224669584211a4d223e79784171e092226138918b1111218e4318de71a3a0a0c77e46f9a2d21be2445c27126e507260e483a491132ff49288bc6910f00e46a8488588423c2237cc27126e6459a307c6f90c1e0bb46d94135826a07043c948838d660c6a440c1e525c121fe359915a85c30b84851409b875e026c19584ca8ec70af43b1487d81224e121dbc3b5076e003400a801d2a26250a43cc34f059215f4999486b91fa0e92433c4fb0d6e1de6195877890a705941ce484b83be4b82424c09104d9139e25084e6908f16248a88900908b44d401387cf0b05210684e927a907702ec05789188dbb0d9c36c86dc906b1684195869c905b0cac1a184c890575214a814815a6320a7a408cab90a4a147c556480faac640823d5c5bb245d08261d881f104121eaa403c60712791d5636c83668e0b1a24382473781f203ec01e890301561d521b8c73706e11d1e92287472316035c0e547fd807a022c40b8133022a13a2316c5a51ffa18b23fdc32b1fd11fe620283fe8feb050c0c947f1887e1e4a3f7c69717051fb61d181e927aa02bc05d91e10e3a461c0828367286603640fe80268e3b1c1c38e4337866e092a3f4c40507f91f4e02f82148f9f1c441a9831e8f9b094c18347458e8a06cc9ee8575060d1f1e35981f08f8b0e7416183608f8310141fc47b1807a0c123d7c27107491eb6129821a809b40c402647ab8db216223d4d1b70d6216221b5c36b17051e8e35183271f611e0e22c8fe90999161e6c685871c0e3952328cce30ca2105c647477f8afa09b237ecb8516aa2dcc27d86fd16f51df606280428ef30d0c26546dd8dba16221f1c3b507c6414a3bbc18f0cd51da61aa818907411d8e1a181188ec30f8c1fd46b38d661abc2c440bd853602f41da826306aa1d5634481ca8ea70cf4125474f853602f415382630d9d1d2e08c82be87370d541cd474786aa02443c0473786aa072a203c4070e6e331c2008cc48e6f103420c8f828e4706d40e381048e430234074471588b2114c0a987148e2f1c5c667872119911c5e38b8f8b081a3e5a38bc7170e43102c2128cc68e2f104c7c44715aa3e1d5a386c5c511591c160b481ca87af336c2408a4c851b06ec0d981948027008406d80130c8244348f082ad051904be3208fbd007a24e41da8021051a0f5c0b4812f021e23141b187070cd11be63078d5c8de729dc1c2838715011bc60ed883080f3167c03c46eb81b603ec847893902d2152a369c2c50b11178e2f18f9a880f3e2466484071f091b3e34483b88c37008430d46bd827e04e41a240d5811a0352355c13f0cfb04e40e5467783d2040a32cc30f2575144601e8057263202242ba851104cd186e47783648c07155c9b64141828204ec0e545118042009c10e81690582180a276c9210395073637286eb1dfd048e355889c8223014c9e840939a4e103c690405585d60bbc6fd40518dae1442022c055039a011433e80510126048c8b485a3270200442ed864c8127015403a811108ae5374008805101261bcc02a43dd868a009a0e2c6890edd024e08881cd07ba0a7c044845700aa0114190867d0b4600fc03a81c5007e19ac0fd809300de076c49081948127022495581fb064200fc40c9393054a009c466868909620e9c2da8093069e0f1e2be82c88223015402891690cfa01140e6805507ba014403a80110bb60c842d1803f02223f3c3209009128606ec0d981c1011a233425d84b102320f1c2be82c504d90f1e844846286d70c9c5a841118cfa01140e6805507ba014403a80110bb6168c326954102224e02102c6d30d9d04466ed897708c614ec1d28863040a3bd2028c11100a2168c2ef85b907ba073402283210cfa1bc443a938105635274794411180a2168c2ef85b90af615d4a2e83dd00aa073402283210cfa115c276807500de21d4049829f2701024e01f866b26324ccc0ed88d912421dbc4a1819509620d3c2da405180aa51e402a8075075e168c2ef861b05c20f1c02283210af615dc2ba945d039a19f401f805108ae0dac9c982b1054a0efc096813b02210146022832107a2296c1d785a30bbe186c17083c70b7215ec2ba945d07ba01540e6867d00a24db401f806f0cb200744a180930cc6487435e8463105e13049ec86768d7b15ec2bb844902231a74088409387ba143c09d808f0126072a32cc8cd097612c428784470c5f24ec28b461b80aa1c1c88d4617a43a2cda1eec1cd0b4618bc0288045039a015409186bd0022112c22c867d0b46198432f85db01465504037864d0cb20f7430b81bd038e462c04b461788aa0cac1a1861687bb19b4225845508b200fc01384a707ba0cac30bc61b098d0f760e383b1231631145e48c4d1802314c30b83dc8d7b168c8b4862fa90a177a295c1b5038e040a051c5db0235015605185a30cfa015402283210b8214ac0a581e515a914ae2d1867d008a0c842e085e70c922b52256ce630bcd07360e684b10d7a12b433e85b70a5603049a88463052a4c1c941851725861c4caa745b7816a118c04a82948a5718bc0e684ad008a0c8433e85a3007e0714aa081410de2) (ReplayFast.packedGroup 6 0x1b403892a70802398c009866501ae152c89e811307b9035e10f913b0aee07e406b87ed073a3fa458f85b106660cbc59445b1a52a3d942058f608b3b078c26a812b0aae052a26ac21f05fe1354a7e81e300da10042ab8e630026086c0ee859d0b8a04ec1ff8ee68aaf04e410f82ff254e01c42d881ab2a3a155a2d8c01305fe04e42ce8145251601b410f870d03c601c420083ff061e07e4332949708b217a425c858688031004a8f459d843e4a9c038806d043608542ba8557a21a226c2a442ff843e155c44e934112b6167438c863d0c7e355c46485a10b620bfc18b45b1802605149c6928b166e37cc6bd82f71e6516762ce928b028a0bfa2cec70f0b3a0bfe2ab85b11cc6004c44881dd108e0bfa448c13b043e155c2e0831d0b3e17b2423c21f108d1676387859d0aae01b42d89083043e54744ad8013166e0ffc3848feb127916c610f806d03c64d4c2d8888b89f654d23fec35305911c3e0a28557043e078c03685b12106227418b45b192b60374aa69353222e54d486c87090e1e1ff22abc0130aae1c6431e863f1d1e05149c6957525162cda2abce8f0b62461c2ab45b18e1e19a22abc14529fa004ca648b370aae0514a64813900e201b40f1857b0d6213a42508901004e072c0b688c5120616c4a5e455783c6004c0a294c9166e1004aa9938c8803445c2ab8664862f0c5c45f8f1108023c1210cc05f043102de6a882251ac902ae05580b7004d211e44e936d108b3b7c2008ee0900f199433484550ad11fe61d28edc8e0b0df458c46f9951e0e245a4436f86de4b62356cfaf1685186e1c1838115210d2e6658f9f084a3e4a07fd2930b760d2c07f461796522cbc9e28b408b671c44403454f884210247c545118a964e6c63943ff89de185a0eecb0d16520ca458a410387621ab207dc921118501e65fa8252802701e41ff80fb08b252841ff80790206153c07d8013248e144439191e1239616eca4a861b03ba0db2009c6610b3e429c2de80128a23040c07d8ca100f20ffc22c8ef108323bd207dc54f00f2040c8e5802101f603e428885b3112a02fc057836d00da180e01e8705004d16ce03c83ff08b2040c7788ef50b66100477945b387fe180c03c454f80f20ffc22c94a500f2040c8e5802107fe00f438e851108b2153c05f80af06da3f441b280590b65153e03c83ff0a22116408194a71dea105c778451180f203ec08183ff04e2491c09790a680f304041ff810300fe1be413880790a9e0ffc081807f0bf6222413891d1281e4d4428888908a9f0ffc081807f0df209c43fc807980f2153a41ac40b1de51fe60818efb04e201fc1ff85fb26a2503c77a888908423bdc288c51102811fb610a82c1004d1ab62df814087b706f435641eb84ea32620e4c4271949040e081827107b607248c3904b020250040f547af83de49b20f5c0bf0fd903fe0f580ff20ae1fe21a3c347245e16222e4c03b19ed139e35885c8826304c4273474784423a5237ac6f519ed0f6e08183db07fe114caa6845904e24dcc2b4918689ab1904a6243db83924d4403883ff07b632fc22a929304e2503c0f188890a921d1c89e861f02064f548c386490c7a4fc41d188a50ef6211a1edc271281e0ffc0f19351111215243a381030c3e4f540e4913d01ae078c88b807100da503c9a89553230e1cf49bb86490c7a4a2c452938d0ef62404464894f07b613520e4c27103911b866978dfb04ea3ab22fbcd0719e5157e6f78d7705d63b9218bcf0f1e06100c79142ff9bde39a41108ee48207040c1ff82ff0cc20c5c32f84590df20d66abe94a0862f0ffc0f4866126ee0ebc37c827101f2428c33e83590c250bfe445810283070ec40e5415182a2328a081d351197e09c41ff940f0206417c0f487470cc21be432f81012afa14ac46587110c924a2c90e88a5106a0e8c57781ff06a6060a081c3ff0a56503c9a881010df20c5c88687af03ba0bfc08180d7119617dc038934112b6157c29a86e1108a0cfc56a88f691970ffc37c86610a560b82463cd1f1bd209d474e48bf882a10247804317a81e0c5c1ff827103ba448c3a3431787fe167c2fd81fb0df20404295865f04e20e8418b854fa14e22fa1ffc54f0cc90186030812d07fd173668085cd1a7123160368903118716fc1d047378a9243121a5c34b07ed1bae641840d1bb9153e37c854f0dd60a7ca57840d08321aa486d88ac8dd7153c37c829f113a22b439b8e630dd5227646280448e6f10540a288a88dd7153c46182710df22274755895b0e6e0e922a7c6f92a3a09c4461808926324ccc320854f214e16f484e85a306f24da41d291d30dd610647788de905023c2a375cc8519660a046504379807a1baa1a4c40106910db61bc836d152a0dec55048c5a1b615120c3cfa1030e394a461c27110c6376c37c88bf20be036c08181dd074922fea8e93dd227922ee76e8de505023bb245bcbc7184a0a0c5f248b389f64342457c41f196522b6a448f0a9157379c77d82311941228e63682df193922765fe8c2504ee2f92286c50d0991226e048826d04d605a4320893886db0db41c38a9a86f30e141c8837916c51be637c866500ea459c22c94a48df31be48b3807508b2176c391889a8df3176c8b380750df209c475592ab114654b444e48a7990a10646f448a39dea379c65084191de2228c2118ef6914712fc44fceff05ee)) (q (ReplayFast.packedGroup 6 0x82a44dcddb069e218a44cc2df1d95223e17582d51bc52116422888e912f37946b682df1d912256a0b832a8f8f190c3e3473784e21cda339c0550ce5224616f8ed0910b0bdc6f548839bda0bdc6ba487985ea37ea0d0c1a11bed21ce97692b70c8e054a03dd4c9197a01ea422c845108f22147814845882a210620d8f269053227c6f347bd88f211dc92981b303821ef2408c3dd0599201e1ee9304834335fc17b8f3c8247048c0d0470d8bae1c345c347fd8e1a2b8a3e3c3b30f8d1fbe7ca8d4302f636c23f6d57f24a51ea66a3817b1b691dde872907d20011da69f59468833f05940cf472788421c9a33bc9010ced1d1629b84cc8e6f25dc6ed40018b220002241caa509062ac2393c4091e291aee7368f35044a37d2159c2b31e1105ce0b98a74853b0a7455b85d714f90eee1dd86bb1dd61ae4777417395962b440b98ac08e2b190c23e470f9a5637dc13f8efa8427084c12d470d8baa174457246fb897a117a159ce67044a37a206dd2a700ae4a9406d82b28def37cc693827f1ded1b6e77b8f3305ea35ea369cd7f112e37da356c54d102118e6290895e8af304aca1d43a9836615e21c5c02107510df61c5837c8c370a243bb4619851221e230bc2a70e8910b6247842c8147056c0514613a532250a305c03523cd17a62f488728a931a2c3fe44418db611022a2c545008914be0b7860a81bf037c29743b5876a152208dc15b0235183e245910482b7056c00845e98df6004203cc20300f10d7e1da835e86170a0c18545c58d6a4e8a2d8c1db29c91676a5594a28acf35b46f282f71ddd15866a88d6904ea33aa2abc8991ded150e37c8b288a3737a478582831a3d14366a88d81050633aa0b4c08905124b1401380bb82d202ea285cd711bd20b7c76644d5801e0c12265cf0d1bd20bdc6b844a98c1e4a52240c8451dc90ede23084470a62119a0fac00d03e90eb61d68383076d0c6644181f9063111ae42085e488670a541ee826e880305b448543dd852a0d3c14c43b7871e2a721d6cab507022e1218ac7ef1709098628d84b508d5004e18a801284bf0d0c27440d984c20a5205dc02104be0d92055c1130395004e05580c1002502ae05d80ab113a004c06c829508661184a938531260d0de600e816d174d0d1e096921d0e360d1a1acd03109950cde39386970d850c5603a80ba84bf097c36983628607253c7f4430186065562129c3430dc504ce09984e883d3127428a419f812209ba0cdccaf1cda088c6fa4115898a0454991415b80260304a3f412f8a1a133206cc629002502eea29801281574584009c0130156078c0cd80ba802702ac06c8e6300264e0205dc0bb002602ac7318ac3273e036605580d900ea03fe2a990b881b302ec00980ff15964a2c27e873b01b202ac86c93832a8e3b8207fc01301762b4456780ab1cc62b0c06c85cb07bd036605580d90176004c3328609159e02ac7318ac315a203fc39d815a81ff02ec00980ff158a02ac772880709024a4c56540ff8cca078caa68453222d036603a824a81af1ea40f840ab8156078c06b823b047a0cec85c810123c2199406d83010e29035e05581e301fe080c5fa80d70b7a186489a81dd06b244343209351010e54741bc933281af02ac06c866503c6080c5fa80bb00262b4406b910d01b642e489e812f0ed219f206bc013017602ac06c86650c122b0c0f180ff01ae1cec567815b82b62b2a06cc0ab0e7a07a407f80d9047608f419b917f23c20c048c340ff84062fd402b91e100bd03660f491cb0e7a02ac0fc80d70e1a443432080db218e0c541db40d784062fd486291350e3a094a055c0bb002602ac8b48ad1002645a405d91cb159e0ce455f8da915820e5453a83212872452c56540ab83c6429c190801307ba03fc120833b118242e408091e1282603648a585cb03c6035c8dd840112662c245888b43164a2cb41d686a30d2e0e0c2a186390d86217c42a8861101a1ed441487d70da20ef47da8b39033e2a2ca488fbf01562ccc15c84a90231100627b840116564ffc05f8a8688030f7c58b8b310d4612049bf40d781ae13bc3c640ff87ba172c19080bb00262b4419f8ac3159e1a5c1d9838307be2b2c949928b0e7613f40a284bd21b24e0c07f810127663e3a1efc69709ee520c12a43dd87ba01d412343dd8cca182405d801315a22b0c567815b07ba2b2a0adc1d909ee056a1eed2930e764364403437d8c364fd4595417386fa142a0adc38302b5035e5948b490706185a05dc21f01ae05cc05d85bd27620d620eed3b103c61cda05dc0d70176398c0f1801307ba534c0ee43dd87be379205dc17301ae087c05d85bd0c320d661018bf503c6478439b40bb843e05cc4ad835902560ecc85381e301ae2304009810121720d1406c80bb004e420c10f951d2632358c20093630b060e741ee440188b252821eecb1f1bce1bdc732435982e6087c4ad934106b2035c2b081e326c64b9442786131192168c2b3435981ae05cc08084590cbe087c330835885ff1ab4592417381ae24940b9821f1f8e035c080866508b21d5a0d5c641291d05cea5880d780e201b40f1821f05fe035c0d5951d2a26443406d889b0a95035e2ab821f05fe4a9c0fc807100da1354095859d01ae443406d85490122245c081890302e61e04089880b0635035e26a82ff03f2155c10f913b0aea15ac43f812b03c6) (ReplayFast.packedGroup 6 0x180a326c15b0c9900261d880088b671c642d942618dae098204dc73d013509462458250824304843ab43df86620f7a4cecfcd1d0124a65a18b390a462a2a214c42915662aec28f8aae8fdf325464547ab86fe0dcc1c68b6288531eac2928521175106060c087ee859f132492a92b3059e253421480268f771eec73841bf8c96039c0df48d18d6e0a8a43dc87b11a224a23f3c7e711ad266e15593dc932b0ceca6948d184fe09cc68a487b99fe377c13c8e2490f31c2443c47cf83ae4f9a196c335065a29023a8c0ab058d0d2e3a8834a8e3f071c38f87928f8f3e9c2128cd08ea310842118cce87b7369471482f71f49094e2bb83db04a51ace3c984790c8e0ff22d7c2f7190916363468117133100061fc899b08961154000813f028a156c43b8a5b02221eda003c0570f6d000631183f908aa1164225899b0022169c138832111a20a2c4ca84ef0bce0cfc35988770f8e05d41cb87f522ee058452d896912da52c42bc887b000219b40d0870d084a068c3dd88830b1a1d446308c97195616bc2f980068f8f55041fc844b11a20e7c2d3899b132a0cfc43b813d0c4600443a08a5b12d225b43e782c30f8d2656468828b07f2115422c844b133600442d3913f1fae16c419f839f132a25a43c994090c8525663d0900112b1266e1fc833b133a112c22a899b028a2686263899fa062048a4cdc2472a0651342dd8477133523461fc845524261164aa085e305f223441d689171dfe1a5c50d499d87f2112c4b7899baa82265652d88768f9b1524a2287cc92df08f411d833b08f625bc4ca496988f63f1c4b44999929a190c3c94997a736064a4cac47708f2016c97a499399c6323c2128c7e932331b46bf84131ae51eee6b282f71b7d1bae3dd8f2a8d931bac6ef418183021b224c7ccaf01da34a24c6d151073d096e107825a800332d479e8d2f1bf603b4000452b9df61ae477f43f987f24e4429544d5a88a1354163496d92da0cfa44ccd6f1132379a1d9c3b3067d262e5e9857717b114ae1fc852b29e526260a2943692cb253423e452b87f20514295493b891a1ab2422cdf50fc23c1a3b4cf030fc237ba295c3f90ed204e409f862b0c46030489e93510a5603743e0941d1276128405647f1804e25343f8476987f201643b48fe911921b2c1fe476987f2188c3158877024621149de800f2a8213243b48a5b07e247da422c33b12c921064228840918323046bd48419e4621047814985929a205c23c47c1a67e1f024c0c3c50e8117a605492ba87f30fe4a52435986b2048a1fcc59f299902a687280a881c7538c07180e707f10abe2f49151055d02a6054951f0ad64eda111cdfb1ce2088c65a493d927a48723ded2c30f7906060bf818119d925fea58830f024525f65ae916317390abe15f82ae8f571eac5d74979960e2bfc2928a7e92eb02a47e34973a0a60ad244fc2db113e378a4b8d1eb20324aea4b7c24706764aea4b6c6b3129525a623c847701ca52e2054d0e52a3e17a4a2182ae80532f5c01480a9255d1d2e15781bb03821d2a0c8c1bb036606424b2d317206213224b0c6cb1291257e6f78f27046232a24adcdf51e6a08c4657435da0e21c6c49d431186220c4c0dfc35d037e072a180d3e528aa0c024accfc7042a523c02d847e92af123c2468a28929b03844b844e78c86139a4a5d24b067d139e1f884e686bb072c1ae88d6928705ec6a54941a4ce2c1249fd019067d24ee09684e901af1c24388871901ad24e61658127029124de164941707c124ce818865490f31c4438c871b01ad044e08982ca8bc721e42f14919901621d22dcc5b929490bfe17f8919170a0e4454e4919870e0e1455a401f83ae007a1b5c405039606dc070802686470dac191833116b5245e68e8ef501da3282440c6b310e916e6440891710ea1abc2dc811b0bd9245e1218ad5122d0eb61d6848f123124be344908a89a3023426848f5801e4dd2192c32511e924b606280b30d1124ae0ea9470924f2b841c18b00924b3bfc77e86e51df1248e67580ed1aed245e76f8917193d247e5109379144d246e5108a27141a28b248cd46d28f6284248bc4191dc924565658909891e28722f8c5f125a51eae2918ba485bb149416e425f8f56162449e825e920b330c17b8c708427190410949038c82184a2a3c5970a8e080202ec05d2a8d025e04b882f12b123fe2ea8b4484af115412b421980f20862478d51f11e103f605780fc91f32b5c1938afe852f2b0c55f8297158123d65678327157d053e0d9814e91b7287c51548d59fba235446d8efe864b0ccc1928b1491e711f40729134863b1acc18e48f19fa60fdc5c785c3063923be32580e7056d23b629891f891d73e0470f82f71b3d23a61168e2091cb148c53248e3891a4b0246fc2d71bc5236e1768de691af02ac16648d59fba3b72469c64308ed23465598a1909262ada450caff092628aa2e6cf571b6a0b7c727428596de0e042414187830e0a142e645e38bc63892142c28511411b7e18883510395195632a86de919f194c6c048cb831a06240e548c98ad642fa43ccd7705ea3caa087c8791aa102ae08780aa8ffb1c447d6418b86a2062c1cf470d8e1a1ff2462cd9d1c3a0b7c7a348c38d060f7416448859ae6221478c4183a8c21a0c089c113021e060c16448c185ee37ca339c6730acd22fe8878f34913f0bc444c420b8b5e))) (q (q (ReplayFast.packedGroup 6 0x534c84a830680e302441ad877f11ad01b60f19411002601c403a85e700f62104038814500da13ec45c807b1fa101c603880130bce02aa057c33918e621d438486870a220f32055c07b294901c6036812b06762472036c01301fe01d42f380dd0182037407f80f900e201b405e802103c602ac04486030d1205b2055c0ff015602f414e953f015d02ae05e80dd01fe0a7403a80f900e201b4010807b03c613ec0818fd101b654fc07c809910e60f1c229828f1d563a3c055829682db05b49a2429d853a03fa0e3c145108103fe06e80c101fd04166bf841f18d903fe1da80bd0042037441d80ff027a004c2f3807b01ba026414784fb03c647841d940ff81ba02f4010883b00f6037427d80bd03c604f419e8099051e0df48f087c1080d02f606e80c1038e078c1ed810501ba03fc9bb870b07a201d4256806d0802052c09383c703c6052c0dc807501f201c400980eb074602f4952855f1d1e14f2200c1c701ba03fc07c807100da0e8c08185730b0a1a7433943db89f60d7e096814a820b0d7c1d240ff838e03fa057c0dd03c6052c0938105015e242a1e3d2b710e615ec40b43b5a27e42e21d9c7c10ead0d7e06080dc838f0374060835f038e07040f180dd01f222cc0dd87c100f6004c1d2938f0ead0d7e06e807b03c642e4036813901320a3c1a2867d288a0e8c30185730b0a040634e812281bb44f40e08101123a078c0a5909f01ba13ec976807b0026179c7e840bd83c6152c05e835e870b18344a2436ba6c24fb447f42b7933e1322080c10100ea004c2f38101053b051403d884081fb47ac15b88ef28b501ee03d80fd0ce50a162178e7e83174bb49b286b12add04161d28020817f47ac12440ad8df20e1c1c28aba80f701ec05f86ef00f502a665884111e2901ee03d81450202010439191e103c6412408284b1027a004c054821f0bce52c40fc87d328c62402054c07b028a1c8c0f184fb027a47843e0810501ba040425884ff097603f400980eb01520ce419e938f015a42cc2f1870b0a7902b600980c108b211340c585150342048c30c80ad0d4d02a603d81450e46078c27d813d23c21f040808041020a12c427f84bb01fa004c14280211202046405485e7067e0b041808716815304f40a291e1020201040f18105050a0084480811900261d0406e8723209213bc190833b126e4a0c060837d0bc62dbc531848303a20f6c05485cb12762702142c145020203041d240a986fa298c2418b6f015245ac7da87d10e2e1f1c49d880907da1a5c4be41dd87ba0f1c219418ba6c24e0c0ee40a9a29a48aa03dc1e300f644fc082407b831601ec054807101fa115429b8457004242cc33b886305321c244d68b370db5062e03a83b3015212d449f807b0272004c03a818b01fa078c224853708ae4d44439933f002621dc36d82850a9d07767e28dad05ee38da03dc01300ea062c05484b500da04e407e81e300f655bc80c89670e121c4438d8761267e5114091418b8b4623ea03dc07b01fa048a03dc0a900e201ec19c81fd03c60e7c0c582c11202152a03dc0a900ea01b409c81e3002651141da821503ba0ebc1e281cb267e437c07c893707260d3c00980eb08aa376c59b807a83bb01d419f40ad8852175c056416d80ea4a9484780db076a15d442440ad928226e414e40a981fa131c05680a9067224ca054c0ad004201d407e84c702720cfc1d981dd00ea01c40f184a1243e2404485883102da024405485c483bb03f426384010ca902b607e80ad06722682056c07501fa131c038813903c60cfc1d9839f015a15ac2b9953906d612840ee921e815b03f4263839f2a760dac25080ad0af607e42c08e8c815b02b41d2436b898e0dac20084a5298d0dae2e7836a894b27242c3440183fa41541b5c1e3094a21a448541dd88020daa07ec4c1097e03f40ee80bf009110be72b82211d21077600985a9097e03f40a6807511f6130425c83e503c6052c093812b28c2053403a953b025a070c0dc807100ce1a4400988c90d3a077481f85cd0a5e10bc72888f905ba25046db45cd8b9a27146e68dba8a5f04b43bd89c90a5e1a222e6caef0b99271670d8f4505be366a47dd3150a8903f625f84c101fa271c07e84c103c601b403880bf11f625ea363ca89125103f625f89c50b521a7436584bf098212e4a9d80130b5223242ef869d0cfe161496383210d220f9407e806700da01c4317842f15de27246dd86c70baa2e7a4e4c429174213d45ce8aa9172d10be2e68429085e36dc2eb8cee885f10bc35640fd8b521a742c280fc938f02fc2d849c580ea44fc03a90b88d8f2bbc2ea8b9b09ea2eaa07ec1e3227e0fac07e442f891a174421786c681fb03f44c149c39f822a7a4e0d47116b233924dfcad10a4a2b2a4ddc1c1023225324dcc5230a4a2bd24dbca4f14a2147c52b49b395922b2c28f8ad0916322c46f485911e1126be8de8df6935b00742508132809b487c02642d985b235aa4d5c20d241d16be63685af19691ca600880270e52032a4d4cf1f1e72140c79649a78c520fe24d2cdef1dea0bc46bb40bb803a02ec137498f931e3c92390c2a70e411ca6490811884a31ca4128415b90f24b8a0abc15b02ad1eae3d58b1e934702cc892499b872a46a245bc72d2a11222644488b68c2f06ec30b45ff8bfe266a433c70910cd1a662d0869882d307ec0b446038762) (ReplayFast.packedGroup 6 0xc740a5830512c616ec01e845f097a101c2bb82cb0ca104063238793038206cc0dd847702a61c7c0808253060a258c01e814b0df619ca080c64708ee054c3c980e107e611ec2bb85750ad60a3c167843302010b3e31485770ad60fe43db833d0d3a0002147c5770ad61a74323847707e600f403b85c70b864a442bd879301c2009c1f88145038206cc147845702d6131c82a8122851f0b3c09142538b8e16ec1224191851a116c0c842098a760a320dec6470aea25dc9ee879282f715ac226845702d615ec06289210aee091c122814502f6415434e84c682f716d425c8122826b248489340a79c3a102c70840058062029c0bd8005023d046627f8967096a49f2082c03f00ed03ee1698eda80f3091403c90bc814719a431f85688137028c22d809a8147026c22a81190146026c227865f0cc2004c00880fb0f261c7c0dd81c10ec6253207dc09b0a6e004c04b86610cbe026c31480a3043e115425e80fb0412081207dc4bd04121da204dc0970b3e197c33080130022139404d800d002a007431480a30fe203ec22c84bf0896094c09a8209040a00a40828f24826b058c89340fb8cbe028c33087790c520ec41d787ab073a302a04dc0a3026a18a432f866101f6026c3bc83a506fa302a07dc0a30c3e04d431484e50bb6167c32f8661012e004c0088459097e12c422586e3037a0a3c7928209040a56143c9939d01ca03ea147c209151106f6314859f0bb6112c0098011012e12c437184bf08b2028c09a84e50cbe19840de89290413222415e8122837b18a409a84e50cc2004c792911b074a0eb477c41358c52197c33080a3026a11640cc91272236214a0c0c1bb0366064a07dc0130022176c2cf85890cbe198407d809908b20a3c3bc4135930e1de207dc0fb002600442ed859f0b12197c33081db224e06044bd40fb802600442ed859f0b12025c09a80fb094e12c4013811980e6010a07dc0130022176c2cf85890cbe198404b911b037a1c6c357868710ce0fac01380fb023106f633085db0b3e197c009801104120e8a09ac1350b3e198400980110cbe176c36b8589094640fc3178181837a0fac3bc41358bb613942cf8661002600442c4865f012e157425883eb089604d4136807f00520604102871f0f260af41e3455d802600442c4874909f61de41fe953689cb198487144e1833200a2261c6ad1745047629288e4820b2a2408e4103924a0414081448789d224fc38490b2868f084444042e1880e0b2a156c06d0022095a13ac06d002224b20f6c0e324a506e623b85ff08f106d60dc81bd06e1044e15e8112826b00842df82ac825f18d424381ec81af1ccc19a93a0812f04bc04b81b50cc2197c2cf80130022028c30f834304ea035c09a84e484eb197c04b812f0bb6017413a8455062d09d604b865f0cc206d4051832b0686131a097c59f012e06d432f8661002600442ed85f90b120d0c19584c2812f004c13a8407036a187c12f80970cc2197c2cf8011105a046c2dd83470ff604ba13ac0972af629a212bc8d91f55025e12b809684bf1984170409780261384abd8459012e33541f2859f0b960534190825f213a52b42258a25144e28acac2858f0e6207dc511425f802655ec2cf80112a3a24f204bc0130b3e004430f957b127a197c009801109c218a4abd8096838710242118ca4812f112c22a84590b3e4274577819b07d644fc83585b1139219740b59551012d06d660b81b50cc2306c32f957d0812304a0dac661036a187460d81c30c52462c5fe80a304be15745f28275051d15760e18c1b04be1164444425fa2f62cda09ac5bb00ba04d412f454f8bce42742dc454b80da4ef22a2c23f0a7b015c297c03d00ed144602b807689c3258c2a2430b9fb60c2c3c385650bb1132601e939303ea206418244ad8e121cf44a544439052043e221810e86b73f4c7e3940c86231ccc3614297932e066207ec0fd200102fe95b80be850b39fc6e6828482270c4408942558ade15ac98e40ef83320d6c014ca8f005255045454029852e13dc0148a8d04aa03bc6b18a8684ab132454240ef81de0cc454740f38b261a4c4324029951e01b450781d7278e209c3eb8a9109922a1434b8255150e00a44128a750ba653ea014c06d141e075c9e384c910423fc440d904f150612b431b906101a2324c42d802901e513265488a8f00da283c0eb87a2895b3fb45414297852e123c0098a0e82ef376c44d8177058d0d2616382c9003a1dfa13ecd11069209f20e6c1cd0749129614a955504ba0e7a241c815056110be76f87e11bc903c67f980f088230054006807780da01da1f7c06d01950f86296849d12a6157438893ce83ef13d435083ef03ed0c4e0f8831307c107ee0fd8689057f09b413582bf0771101e007801700ed100602980e8879b3b5c64e82311bc50f1e0dd89ba876b0fc40ad41eb98ba1fbc13f81ea860f1cc418343b3915e3c2a1adc35b167a1ea21adcda31a7205f47ce43078e6a2d1214ec70327550a5e2468a8c8493143c23040ad815a2e241c88a9e83c7169c1fc41c98c3217a2054c0a9081e07220e6c289131905b69fc8b26823b2ce42918b42820b1ba40e68f3e82073cdc3738f3881ff04146b840f98e0a2caa06ec5030239036e27085c30d0a1ada060c075049102f61a7875081570e9475540918c222a0203dc1f900c6009a03ac20317ea)) (q (ReplayFast.packedGroup 6 0x652357d1091f551ab60ed806d0022426c4c146ab80da0044039806f02fd1a4e096876e81af075406b468780b2259206dc5cb01b50d1602f83448d0b1a5c7bf467d8bce000a1ffc3ff01dd19de1a783128cd3165c89582008ccf408c81745ff9c26385c2818e1a8bef34140be8e588adf0c3c2a44551802223d498187f107f513b601992b72b09135626a86f489c31384110822f1d25135626a8221045e342a270ce5b0452374226acd03045233c2264c5ff0d79121e2ff86aa84bf17fc12f44058bfe13221ebc5ff0f990c4e2ff8312822717fc08943cf8bfe1b7a038c5ff00e102f62ff80bc877f17fc3a841bf8bfe06fa1ccc5ff09a908662ff821886f317fc46b43718bfe232a1b7c5ff112904562ff811486db17fc3f441418bfe05021a2c5ff0f590d0e2ff86f080bf17fc02f41b78bfe06da195c5ff080903562ff80d4863f17fc1df43058bfe0e6217cc5ff06890b862ff8342857b17fc41842b58bfe0af2152c5ff054907c62ff81f0839717fc0e542b3a46a1274a6142ab87ae123c66d429d80b214ba135c957144e124457e40f986da00a41b780f884b737dc1408f3a84174e9c2e8848d0539061639e83b082ff17fc0ed84ec8243079c1bc410584b6184a05bc86305f21382001c5ff0006036c0828df7016e087ca588e8f027e01b417b8f3d0da60bc434194bd273604843d88294824317fc05b80db1bee000c08281210566087ca5882f1297a1b4c17b8f3d1e763aa4036840709924c143cf85f68243087ca588e8f007e152c0a2832b2991041605b80db1bee0bdc79e93170da5036ea588e8f028a532421094be8007000c10f94b11d1e0514a6481a10f7608940824003843e52c40368e8f016e04fc06d94bd0006128c341812102fe00f42ff84070aa20c120bfd317053104862ff80d504d5041620d840f1bd237ac002c03f0a95000e06d94bd016e128c002856f0ad6087ca588e8f01b6000c0368e6f020a0ce41704105898204e409f8145067e041425b848712e60482082c5ff05561f9a002d2c701b652f425180b68007036ca58821f1d1e04fc0368011000600f400285a9030a005c082400581b6000c10f94b11cde01b420387430241000e05b86bb297a05fc14d85f700620ad415988b126aa1f6c3f1878f0ee61d7c08f800505e2128c00181090e1e36fc34182cb05fa082a15ad4b1043e3a3c09f806d002200fc2d48407030b184c0c287190e161a0c1e7894a81b7087ca588e8f028a532403680db056a09642039305063e00fc2a5832b8e4e52fa18fd4b11d1e0514a6482b308361b4a15ac5ff01b60a241458e8f043e52c403680d5027239bc0088ffd11ba10cc19f896d0b520c7c09040db8bfe3a3ca5880d501b609ae7fe826a81b73ff42ff8e8f043e52c406a826d069e0ad406d8709078a252a15ad4b1241e39bc26084b70316048206dc5ff2962087c7478139027e0e9c03680d51c0207c419582b5028a39bc34e85a9098a0dc41d2833901b604821b8c5ff037613240c942b58bfe0e9c15a8370816f02dc6bf45818b0235fa1c5c1db0715197e0d5833e8373494c4bb81b88ca318fc92988f285cf1ae46c1426f8042162413786d901750b967ac8a36835b17fc0d642d185ca0b441738d52855f0964157405d8c7e0174ac240d78bae035a324c1c729490fe61fc862c8c7701b452d43d987b201f4988461d84822272306c9a70529180e0378073004d17fe5e785ff25a2309c17b8be48bff301416f8be48bb3253423c45cf9a5a03b4794413390f204ca2e6d35f023d17163298f248b7f539c795458d8b1a05fc0be8d3a8b1b250c7d1458788b211540cc8c5b00510c7eabb831e8b0b3b746f382eb1add11b6397846c8ae735446c082710502143413b85731add16066bd83e9083635c22b9d3951ad1144601f85108ad3005c0078076836b06ec0da40fd81ce03f2057c1e5015d159600789ac8abb1cec8064537824e4d621f0c4f907c1139602d872083c7189c0f144dd83b201b43e7416982d24c62268c03d130907f60fe858c89470da444f405d8b76017221cc06d14390ede0d9917312990ec6334809b0ccd0ebe0f391f286f313fc46641ad89a209aa054c0a919b906ae0d581ad0cc90c7617182f71bc506b68b481ab0e7a199c31e85e50b464d048648d630356473c39e86670c764d8c806801302460b24165834f1fca0e4c1bc88f5076d06ae8b491cf1ac60ebc0d5934104be3fa42a481228357461c32f81ab020e47fc3248455294906ae31481ab22d218fc3208713239e1cf418e80a30896115422c93b91e4a26cc0d6843902f50c76009858e83570c74324884122d2358c0d594bf063a1924a64801312c61c9a18ec73d1ac645a4a5881ab0cd109e626e80e284a7533c12541c18b76026c85141bd9a06378413c8e2a82f737bc4488d7682a700cc323913f0f250406329857e8067191c3c980e108ee0fc41f985bb0b8e054c23d857b0aee15ac2349541020206f41298145038200cc91b803d004e01dc0bd88408067376c59b94c9006507060a281c1036606ec18e83b1043e00cc59b807f0cc621aa019c8a51a4e3cbc78d8df31d4a00cc6e1901d10050ec60a28963080e1a74a34431d828a116c3c142cf807a198c03b42538c8e1e4c0e081b3037611dc2dd85c702a61c7c1228252851f388413b8eb284a715d42b585c70af6) (ReplayFast.packedGroup 6 0x49e37789a081db004c008844d04c2272478984091e4902ae03a913f1faa026c8b480d92a62004c00890d10f1a049c09483eb004e03b408280b50cd602ac59b4105894a0e9405b40ed87d611242608457105e048c05e844281b301d4a9891690bba176c03a809b01da04b4082824100de01cc3c681db002600449f8815b0262009c22280d903120fec90e85b304ca0e8407c85848313004c00887f08263004c00881310aca4d94384900c81b302d406c410581da17742ed80751faa004c008815b1ffa0ada076c0750b3a08fc2ed85dd0c9a087c04d824122d203b42178189020a09c49d988ba81db176c95b80ed021a177412091690d3a004c341831f070904162ee8075286d03b66f484031bd50376221808b873e0f741d2407580ea069c04582eb05be03b42ee92c71d91022e0d380ed0bba4b1c6b682d31ad501d607680dd00ea022a076c105013603b415f81cd053e1064a5741f79e7e09dc75641cd80ea026c06e845d020a069c0fb82710c0a073483e41f785020bcc79f41cd820a026c0d381cd021e3bfa0e6c2f70ae6048a0d3c075057e1b9a087c34f02450416327809b057e03b4082810f190a37e46fd802f10e240942cc410f820a03746fa410581da087c3f040ed80ea132c023850a81bb01d415f94a10bb6026c07693630bda12f425784ef0bba172c06e863f201a1cf427d805d255247ac4b9801525220414228848305290416009897708a2376c43b83df021e0a3206ec5db01b903b62ae938a80eb12ec03a84bf1afa37d417b8f3881bb13ec1fb40758136069c06e80750d221a1a06ec0ed089a1bc203ad541034e0a8437280130b5601d42c984b107ca193c8b480dd0bd6185441988370ffe20f417b85cb1c8619c4085869b0762126206ec5db0bba03b427d83f722d2069c15086e50026026c00886910b5601d425893630bda11341f282bf09de172c2c4868f05de0bd406e90330eb61c9437e937917262e740fb8bae81bb164c372869105ee0bbc7218e15067638f40e685e30c32037436440ed8962069c04d8075020a173c372851d08c618bc150864f05ee03b4300856310661ffc80a8501260e0a5459884851bdd03b608280751a4a03b479043b1a3761a84177869728de07dc5c942a18962026c0d380750c9e0a842268d771af236046ba86e50b2617bc28186151072123c29342a1820a248c03a41a7820a01d425f82a1034e37ea150c44d0b7d069e25f809b0d0e026c28e84630bb61774009801109621b8c25f83eb020a087c3278f1f0bde15fc13882771d5a19ac37886f4820b0afc25f85ae80eb12fc04d82bf020a32cc03a82bf020a1b9465a4075857e12c4082851d0136004c0d38ca9195616ac80691fb14ce140c03a8ca6834f004c39d855d076232cc25f84f9196a516c3728a611949047608e82a080eb10fc2268074820b12c42ee809b0bb61ba4082900d0df212fc04d821f034e1b946c18f631a5e1a546fd41a78136147425f84b10bba004c00883b12066069c23189130e6e28ec2db84328df312fc28e80130022113437186f50df21b9450d84ff02391be60098f2b1352103452c938b1e311bd628e8013214a1bd2082c0130022147437484bf096217742ed873b020a113437186f10deb1bd43728f2b1352296237ac5ab10ed1bc627d805c820b0fac25f84b10a3a026c23181050c5f10fc03a41058e761cf438587070e12026c00980110a3a17742ed85cb020a18bc08e81350541041628e8601002a005c1ef8295020a120a374c4bf01361a1a08ec11d14ce148453646879b020ad679f82f71bf1092615a881080eb12c404d900d0e7a157431f93630bda0afc2ee85db002600442e584bf0d0e439414a8ddb07be01d419d824911da12ec21e898f0b121b1c3478199288a449a03ac24300ea076c1d2837d122d0f7e51c8a2f146a0f7c51d46878d0e494c34cc4fb01c51a1e04d85dd0bb64d8c2f6850f090725dc844860508661a3a18fd241091e0c8a15fc0bb048219ca146c28d057e24ac242848f1642157459242bf890a123c597855d16810a36242848f161e1574588410d85d604320e6c27109050636490831e831319ec217416986023b72045c09b08ce0cf4023803b0136087c327850b111a0b64045828904e217c43f08dd48117026c2ed85a1097a011c233845d1ffa022c9b18013002216241d28189018a4d2c496894f057d02ee0098145097a1ba40c680bb0de20214146923681771ba404d818d053200f414985db096612f493a84bf002600442d0936308ba181434c920f0c7e05a405d8686831b168400984b30dd21bc4042818d0d3a01bc01e80130022009c8b481cc831b00f4008818d03120a949638537004d1bc637484bd097e026c23346ef929e1a72374c5a126821a72373c8a71bdd16662cc83e6830f022491b40ef830e03ba36fcb7509ee2de236dc92d02951b666a88d81050235ba146d09321220a3435544a385d635c201dc03b110e37a201dc03b006e35c216cc89909460b646a846bd83b6064c52e81bb0d564252172c64107610a8e172848f09222cfa0a4ca5d03b605240c981bb0d55086615182188d77048c187867280bf017c10d417f825605fa29ec92d1f55021e0f290d0810b0214043814087c314f400142b387c21c2438382b284bf026c12f4529902614a235bc3fd08e60af2358c165072a)))) (q (q (q (ReplayFast.packedGroup 6 0xdee2db8acf02ca0dea128c1d70b6e2b3c308890f01320314059892d04a22bb407386cf03960dee56f816706f6498457c40258b6e2b3c30890f115be0e4431b80250bc2026428e899a8b6f485457285b3160e16dc885851d0a3e03248ba8af88b6f16dc57245b38b66004c2468b028b87019c80b8aec81d7004c51581d706422c1c0d58ae501d603249508cbf0faa059c41185c315f103ae00980eb1455170e24792788b7f438457f40eb959e243c46c85bf01d60da410483b906e62b7a2dfc48f03b614ec56784ef03562b945b4903d06d2483456f40eb81d606ac57240eb921e23640ed814b0642095c033848f0a9a03ac39c894716d244545768aef019a18fca1895330d96046c92d45b787062c1a2d9c48f145516b60098a2b071224d22d0c06d160628ac248817a872301b45154155872205522cfc969000516662118cb08b270224a2445858cce1e222bfc0b3038915ce2478b808ac71d9482c455f94b605ea07dc08301f6237c6fd44ad81b212b22aec26b239a163a21bc1ab271d0f566798ded1bd210dc1ea443d887a11fa2acc0e508e6154601983fc8a930df41d28132854b190431f90a080170054005881900da4e4c152450f8ffa4f8a253c8c9042d127e396918311790c2616f8c6c8543369c864427f8d761eea139cfc7291e11f20dece2b037a09cc13f8d1684b7096c77d426f84de2672099c13302f509be24782a0826704cc022826f0cca550431d413380420c24099850f0a920fa401f844d08ae190c08884c7094e127c4a686b28a9304cc214450f86121524226847709f6143a2a4c30902660084295c03f08ae113408884770fe2131c250850f80664ada099c309007e008425f84b90b52113423c8033256e55bc38c80210ab23ff409943ff80da0a8a185c59706150c26184844904de02da184c26f0a1e118c6b784c110c60a641488fd90cca0c242958b44852300fc08884e900ed09be2a483ff089611642d3803f08f6188c01080330522252436592b7268609bc2ec454987fe18a422a8ef529ba18ea1ffc3ff097e10a60a288d487ff0ffc214854388960c6402244299dee05ec2108efa87ff115422584592a62025c0cc83ff1dee1c7407885190a8610a477c43ff8a9212e404b845908aa05ec30f95310896169c01083ff06ba13b40c54549812e116422a817b2a62131c1ff80050676267a1ffd55307fe20d438745439dba1afc77d447991a611e43408683078d0bfe05d85e6815b02b427b82fe895f35bc6c982eb05aa37fa0bdc17b0fee3cac257852d8b524b1a257c4af05622102293c06d0c35145e2dd848289d3014418c44b58b4253aa158c4b50fee3cac25f84af12be0ac2257c4af1aed12d60a2855e85633c0c6f78d77134a0b7c76886831fd23ff43f0827105624e54a5444af8dd637bc16f80471da10d162dd8344894b04ac9b3449983ca03741d481828907167c1a2444589ba1b0454e444186fa1fe21ccc3992a0510be33985bd042d10262de834487ef168c1a243f583ce22ca159c52d05650f7e2ba856d06890f3e0ed88b2876304b427d919e873353a42f340b7853202da1bcc10d1ddd0d9e69a82f719ed0d361e7837883930c3c0e440fb85da03ea056c0ad0a850d1e47b842e865b1bcc9ae42a191b60cb415043458bca01442ef4329a4a61ef218ec44d0b46436c17a43198b46517489985de85eb16b423b42f38eba1dc40be85cc857f226c286831d1ec502ae02880aa856f3bdc20d8ef0854328ac52a8329148d0a7e2888002851b01b400842818b76085a132c06d002215ac2ba834684c347dc18c4217aa7a014487f41cd83be1ac2080c5f3046209dc08041b1962603dc0368a36834f05941a141778a9251141a24131842e000a094c129021a2412094cc891f5231a2082c0510cc903c60d788e681df3a147bf40ed8452374a06ec1e502564c9a06cc051048d02ae9a090c90ce5024e40d88210f7e3fc41a681a501e901d60f29285035601b41e880750ce643047fe88c9211e000c04d838501265184963931706820e4c1ca834f11ea16a484381770649026e036826a80eb079482287070e124a140d583d110ea456c095814b00ea19ca049c06d073101d602b806d218212f4341931709664e6c203852f224e145c166880711361b1c1b582a31f9101ae07893d680c30314059806080cb024c69540618b860fd42b2802680bb0a64077405180ea01446f98d7b032e0bdc0238f3280a301d4009801100a2076c46c878c80a301942ee80510c7e4fc4a2d405180a2176c032805d07ee1774009801102b6036403a86cb0d3a0fec00b951f00c20fac04d864d26c617b4165860709d212d4231855105121952028c5db00ca01741fb85dd002600440ad844107f6005c00a86cb2a3e03640558075013645a42268051260e112432682cb20d60d9c14a839f016d017606c83eb00ca02ac03a85dd2a62176c06e805d07fa47ac22684490876005c4e4809b1206263c79b8e6d0e6e37d40358cae81bb004c008815b087a44fca9540ab8bb601d404d801300224adc022806f00e6355c09887f080cb036403a80130022019402282410c7e4d0c337847c80cb026c8b480d900ca115c26080dd0245019603a809b00ca17b490e406580ea44fc0a6823d015606c4032906b1faa026c2ee916901b254c42ed801300220fac0768105004e) (ReplayFast.packedGroup 6 0x2af4562900107da136435080248107147421c86d115961cac04180d101a62af4562847b0862123c31c408395961cac0e9848f0aaa20848818067104e1f5c8cd8ac303ca22ca037c1250756074c1e986a5103e03440698809157a2b14a80916280c30514a50404d8276020c8bb82ff15c2095c0368011022a00f403789211706076c18a82091e6613d45ba834307b6013419d806107f614ec1ac84750a55082609d9177062a08e4592808300da004408a8257007a0bfc570806f124205040a28085004e045c0ed91770a760824913822b26020b04191828f11d504ee04182b922ee0bfc570825700de045401e8b8303b601b400886910d064b1c8dd84a50b520be4013853b244e045c16084c516a20c8c27784fb0d461b148038b74810745dc11c82ff15c2095c0378115007a2e0c0ed806d0022020c0a28139032e0be439484f5004e12845ba4083a2ee0c54041823922ee0bfc570825700de045401e8b8303b601b400883db16ea13d409d8ee7075205fc191413b807a01b409d808509661ca212bd17705fe2b845c1811500da29440ed8011132a2d4435182bb049a022412b8b2501860a24356892f09de0c845c28da9272e2d7c42a816504b2413c3da8195169612f4830865517020ae406c82032919095e8bb83cf16ea2e1408a82bb1706076c17f8ae1132a2d44351809900da00441938287272e13bc12b4287970a0e345c18327049a215442b87b50f4e0c3414382030c2203645c042bb857644fc27d917706e22e1417f8ae10576154c0ed899503760c845c1913f09de2d44351939710aa1ed411c8b25071a215c426885f101a0c5408a806d00222dd4905815d061a0ae424a820306c214dc36688e1170203141db834705560bea1b8d17705fe2b840ed899516a22e0c5af8da917090aee8bb81db05fe2b844ca8b51022a01b400880c9016603144968b250d9e0dc415d8b5f06e6484217fc11500da004417f853d043e045429783910472087c08a806d0016011c1bf439185fe045403681db00221b6a17fd17717060ccc11c9177164a04540368a5100d20bfc0a290e885ff087c64f80bb043e03b445d418d8022063211cc0c9022b45dc3d28b7d022a0bfc190940306d201b452881db170a1b441df8b5106762e0c18a8ae12376360c03485d7080a0e5c5af83910a3a488c22f82df0471117e5af90371db61f0c16688590d964a3c5ba4239a2ee2e0c19d8ae10bae01b45288069064208e43ca879b0f7e217481b833705721a7c35d894a880b2b845c28369164a0e740ff81650472064c3cb851d28290efe8bb8b85077e241c5af43bfa2ee36a45c141158a7645dc5c2917703b6064c0b28b5f22ea2df45c182ff28060c841b4806d14a205d46d48ffd11920e745a8833b15c20efc5ba86a1022a13bc25f8145042e4e5c42a80690bae1efc6338cd92286182c4d38ce6822b076c0c9816524464c140dd917500da00442d88115000e16a44b643bfa2ee0bfc0ed819302ca2d7c5c18da916a20cec27d86cb127e12e47f4846685ff14ec1df81db22ee064c02492230d7a059484a82ff260a2b845c185d7066623121dfc1db22ee14ec35e8ae117060ccc2eb83151efe4d0414b808287232e1436a8b83062a46ec83d85d710da21bc42c87cb0d864a3c284869f16ea1254ab74389a8ee2dac5c443878b1e07fc102438182ce0ec21bfc003000e1922023c2d9008e110a15dc2bb077d0dee9128874869b06ac2af43478c82135a159c027041e184a152c34d059509960d583a484a30e041bf8028831318fc0c4422980a21942077c57b01dd08864b78968836b06bc0da4071837601c2011c0230ac9086e00982a483f30cec13241e989f20aca0ecc97f0f5d0696270893081df15ac27340ed80da1012038c1af00e103ae07780eb045e03b20abcd6d02ae08bc1148d4e82af35841108d668107360c76d82d5010502ee05d81450ce502ee27f82ff0176055c036800304d60ac205dc01303ea069422980110c3e05142d28157110218a405d84bf09f6004c00182b10356163c0f6924504de0d1a0d2c4bf034a14bc37d41a5817612fc02c8fd0833b047424884c282af169402b81451fd207e42bb821b0afa1a0c43f41558022296c21d91f1025e15ac1f4845d08be18ac0aa871320da144c98191e882ab10ec7f394d1037607a2097c43b02d614fc321899911da0fac36b845d08be031ca4240eb8e8e3972012c5a10b7e03ac56780250a9a25e45838a7f025e2c0c0098a2b0b66007e00f912d034a067440e412f960e009453f80eb159e12340aa40eb804a2c1c53f812f15be03ac581955d072103ae0ab802514fe04bc56f8b070e7a18a4075877482af2b942d080250a9a25e458385ad14fd04be012854d12f22c1c53f812f15ca16b42d0412f8726243448880250a9a25e4138812f15a601b4515856303562c0a097cb07004a15344bc8a7f232a096457285a10712004c51590e515da122488540eb802628ac244900d15d900960978b03002628ac247812f1606004c51580eb004a2b940ec85b7159e2c1c45b83870faa442c5b487670a3e13bc57c814d02ae170a097c02515ca07642db8acf0a9a01b44508b07070e18441bd910b16d204bc930851d15da2be421d8515093a2bba012c5b3004a2c0c075884a804b2c1c0ef85b7159e18440128ad300da28ac0eb8251197e)) (q (ReplayFast.packedGroup 6 0x4405480e5020e00cc12340e581c202a424181c7048d0386aa0806d14b6110c0928001002202a42d3844b08aa04c40b781bb01c203941ce8171020e091c0198603028a1b7408b84c682e311ec0b888d30b8e196436e41719e921d520b7d54100da296c00885a7024a000422587930c8619b432385f50262115422c846905461b840918561110647dc17b8dd51be237d46e18ff7186504c603681250002550452d844b08f6110c2fd93d9024503be2bb821101dd049619e80a9aa8202a207cc2b71df502a60bd8131024a02a40a280f9089e112c312943682a7054c08d40f9826203e4092806d02de163c1bf80a88147121c051416f81f204c430f812500da18fc4b4952b09a6461c00180e101ca24540b781b3037601b400888fd0a5e02a20b7c06d074a01fc91b80a8826303e40368a5b04d6167c07c844b0c9103e609280f90bcd04960f1806d134e18a42258a5b04d625a40988002823b168c1a240f9824a014405d80d78c5202a605181bb035203e4a9580d70152115408e94a481f3028c0dd80f9216202a207cc0a3089606a408e864881af028c0dd952b01ae02a60518061035605c41d080470152028c0b781710f0206ac03080f9074241ac27781a90c1201b40db81730b1e072a0dbc1ab00c203e41d088aa81af028c0d480d7023b0f7c9a0825f2ada011a06bc0a320d60ac403681ab0352018405480a320d613bc0dd952b0b1e0aac535895b023a13ec242848f01ae1a845c540a98e76438c22a81b70c91028e0db80a90e76438c22a80a2815307040db81a900da02a4182895f00061924aa5845908965614535820509ca175c4d740a98352526c225800312d602a20e5c87b08b23e1a0e0c061035206ac0db806d039613bc0a181c0839701b489f949b089605eca98952b0b1d070619683210c92116422a918d12360e9448b41b780c206ac1d2804680c318a40d5806102ca0e743d58443262e2262030c62903b606ac0f481c1227e06dc03041c180da076c00888d9039506de0d581a90c5207040fd871d0c3e076c0f9811b036e077c0c880e727ba1f1419f41fb82f6189430f917700da06ec0b2884912ea000c2c7952b089652920f9c17b038206a48bb806d0022171c001858f07e607cc49083eb0ef907ce2bb85c7038206a48bb806d02f6000c2c7862503b6077c2398fe90a7632fc8b9822b03d707f409141dfaa56072c227845314b9073e19586b6835306ac0d481cf03bd07a622c81b188aa06c20efc62903b60f3c29d81bd08a608ac0f98122839f06a40ed81ab00da00447fe8fe9262e19fc340853711b218a40de82f9018a07ec9a582d8837b14ec0d8c19310a6500a0d4c1ab00da06c439d817b075a06a40d581bc836306ac0d881bda62e18a41d282d8836318a40d5837d074a35bc17280511f0e116430f84550362050c09e81ad0bc606f42c38029084a16320dec1eb084a06f20d8c34b0bc506a631483a51051016e10a805b04e504c628382f480d706ac03541079b4e145c469406b82b204c44d3844b00da041c2af831900da0cf419c815300d504c60ac806d020e5214092833d0672157c035c06b0fda04c20acc1a902b20794822870b06be06c40e6c3a908f906c695b906506d906a6464867282db01b42af415980da041c1a64125812e20aa08cc051054104561d4871481bb113423b406b8aba05ea00fd54115fa009427b80dd160a550457e806b004a01b451481e5022a0c8434b84cf15ba0f241c980af04d6007a08ad54115fa2c1403593ff00490376aa08afd004a13dc0358b0515c6550457e8525277e0092035c119015e29f4012954115fa2c14395806d145204540ef812506420c9c56c80dd29a613bc033826b00d649cc04c881d092e1e944268b6515ee147c4a84125822a04640578b05071a29f4012806d1452550457e81d7024a2bdc28f86ff09de14ec06e81cd15b236a456e4125804a2c1434b8a7d00da28a4aa08afd03ae059c29983b115e209ac6324115960a009434b8a7d2a822bf408a8ae2823329f40128b052a822bf490a8ae30d2e0456198824f25e22bc42878af6803f149400f40f780a23f1c11440f5899248da069c10b0a06012c29440d18b2e3202057d54101a62cfc0368a37168a03dc59f8115166a2d14279830701a601b451b81d7054649cc40f88210f321ee442c8ff102322c4c2a0806701ea033406880af1616080c1068acd06d60ccc11b4119864e35b4ac0920a81a72cfc0698b2722221f54411806d146e045459a8b4509e60a8c9eb40d38232034c5934119968e0e3c1bb8159005103de19e833901ee2b3208ac11922ee045459f4119824a045459f811909d60fd4002812d867a1522092c06d146e045459f917709fa00a40e781e9168e2cec2918125164e05b424f86910e89049608a93f3167d04565a381150a3a149428f802907022cea08acb470a9a01b408a8125164e05b4151910a824b04b427d8663168a13ec0f2812506720d7a092c1b1159903de07b8b12822b04941908115164e0ce45a28b131b52056658d813b8a760732092c1db07b50456036854d0546441c069c383168d020e56589091596004c2468acc80df14c4564802915a210e40418ac70da22b2c395815903a6147424784f10aaa477440f8821104e10c44048ff10fae466c56180d301ea019c0378541157d034e0d480d101a6) (ReplayFast.packedGroup 6 0x39602480d700a2227404b827101c2222c0dc827c81c301440bd801321c2163c1998a6a81af004c028840703ea025c1388011007a1514076852f01961a24815805307720dec56a409784e2038404b805101c9025e13880e1007a004c06b939301d2004402480ef0282021404b86030802086c40580f90046156207cc0dd1fa103be13880e1007a004c008857f030e012400d409784e2012404b801b0c2e0912074c27101c2039607680d681c3012433d40d7809222ea05dd20f0abd025e02891ef217502560248664811f0414024c095012e0124047958508963f42024c0952a6205ec3128013012a025c0008a6b07764b1c04780491fa1025604a808f1fa205ec047844b2b0a038404a80130002092c07287af0b1d0256312817b011e004c00080510cc202ec04a844b08aa0bd484e822721c6163a04ac0510c4a00042a7408f811e014406b408f81d2145c04a80bb011e004c00080ef2a3e08cc072858f095103a60478095000203a405d84bf01df547c2dc40e9894e035e04780012a3e0912047c09501ae023a070c06701c1023e04780950176014408740d789f647aa047c0d700a2023a06bc5170002035c7e385b90896154ca9540d7812a000413c80e3241e137c1f887a10636458490482c30235025606b8001012a23543658fe8812b00040098095029a0ea42038d57000a4bb42768fe7089e4c8a04ac09523d603a204ac001012a23c404b8629135604b406b8013002203bc80c9021101e1a3407c85890bf254ac0dd91a1059903e600085a511a9025606b862901d2171c8f5951f257617a407385fb2a56482404a80972aa61c74838801300220004312811b23ee12ac1b1860320c902b605680f8821f000412240d781ae00040a68005012e210206bc09701d247ac06b955320e103a600080970489035e27180970002171ca8f863f030a035c34983a481af000431380d70c42098206bc001048a0a2c2f4404baa820494aa0862314b6112c008800101ae019c08b8111006603a4359804b0751035e2d384550292296c008812f0002035c129810e824b0494151414988aa00442d3815314b6112c22c81490c860124341813282a70004a6584bf0ce505260c087928267000433941318632296a092c5a7089609c4a4294050002296ca68879303660f6a024c06d0002049425780fb097e04c40248455089605e403583850266156c0f081af073e41bc7f44133897e000452d8117029904c600080fb0c5a01260008049094e03ea024c00101f611642608001009203ea092c2d11ada0bc416d8dfc8093000425f82d922c2056402483a48233118c14a83290bf9043e135819d12b503462cd80d0820f077414a825d259d03a61f4815a81c312fc02540d981920522011c4fb0045035e000839881a7140453d82dd0a422a02054c5d10baa0092051c5a308110286307922920b101f636583b50c86556a025c0010146012c07080a300960bdc025800106f1012e06b84b101d2115422c807d1cb2360c72685f70062042c025876a80fb112c05d80d9096201f46ae8d610152102c6ac407d88aa000403e82ef1c3501f6018807d09621154225800102fa0bbc70a8e170bfe034c0859015009620043ac87eb0142122421a40e988b200040748cf719d20bbc68240e988b20004074810d1a6903a600082f701c304346b640d989d2011206bc44b0002035c06c82f70c8903660868f7281af384c6ad82ef1c8102a602c818b09f61542051c0010251023e000824a80c33304474404386224b7496d400fa96e3542006c4f124e500060068125008602a400080510e3a003c09980e10026004431f813108ee54ac0628191129a0e749a581c9058a0364019811a801b0494070813303b606f407081db001a000400980110152031449681070319010e22981330896035c000844f0c3e010c3a492eb011e028a021c00101c2114c09980d7002602a408c844f00a21c740068167240e03a4051400f800204cc30f800d01c2067c9ee80a2801b000407080a9001a3f3c11d8060801b05bc08c80010152014432091870c3e04cc070800f04da0e74006838a801f00040b7800f02a602a432080130022098c15986030085003e08c8001026603840098011001e00740b087810d120e2c181810e82df000405480e10c4a187c0a981332666116c062874f131203620a9c4590152038409981db067a06c2099c629000104c6000862901af038406b920903da039c0d340d78002046406b812d01c2268c054800100a218fc8c3871d002600440ed8073028a180c1c5897b26960e7422782c502a504b62fd897727ba54aa083c1070351046606b8107800202a400a80130022005c30140e1800218a4070812506fa0e94054800100a205ec77884171df5039639d845521c5038606b812d0151035e06b800181ca112c0008107015204640708246820f01b400080e50152112c0838117097212fc01f85a50476115422c81252a82052496387410d3a0dbc3a582af05160c040994117807e16940088111006611e44b083fc820f18b400040e587f20002070d54100da08842af400182f603840369541024a00041518a5b015203942298107241e25dc46381170482105c4d74117815201b40928001020e20ac123410781c202a411e823b29490396036954114b60884083856b01c9041eaa0806d14b6))) (q (q (ReplayFast.packedGroup 6 0x11404a41539cf6384c1128f70829701ac77641498b161614100410584961ebc0824137a04204dc35a814906a61a2c4aa81bf06b5052681081370d6a07c410c8e7d06a2503205dcfe10176509a03ec03d00f9050639e82a08267012498941278092213a08cc0490bd90396024817881b300c41794073a1920252036c1bb03e50136253804d067614ec0368358809b01442f34043808601442f3804d008609040ed833b00a2369c49c84a70245010e02682ad00a245dc0b680e500860cec026805b02721aac03981bb01ce073c06c853b02f60ffc093856d0b5216049ee889305ee07da06cc53b01b1039602688408087013402186af00061444420404d80a2051429d804d00da45dc072844d02f6044e31d82210006091c04d40e580a2051429d804d097e01b48bb874103b606640c98165073a05ec31d81db0326058c0b2917700b6118c8ba81811326044c238811880db168c028917701ca1134036817a81cb0f7c8bb805b03b6064c0c0917508c65494975404d8a760514028804d25f601448bb805b08ce1174064817b07fe02ec4bb80e4809b0514a52404380a20c848bb8133004a026c00f8141029200948bb804d034605642b881d50085052627b820b03ae07120a0c927041646940eb8172826702a400f412f81c61dda028c53b00a2011e0238094818b0a74821405180a245dc02d8664816709d47d5405180a202cc0d5839d0192197c0ed8a5d00a245dc02d9341052e11ac2d18466816706ac8bb805b03b605940ca8193072e02cc0628095040a014425383df067e05ec9b1811501ce073c98c8582822b0854108821b0d2e37ea070c2110d2e086a031c1df091a018a042c19f09ba04bc104407981c23da2035d54100b7016c09980490c59018e247814080b7018c09985a5000201ac7fe9317036e0124464869d097a12fc253955f04e205b429f808500f2016a042c003048a0214422405b80024b2402d407980c604cc25f84a70d323f42035c0010c4618ac0bd806b03fa06dc963867280d700040999317112d018e0a4804900c6179c024806b0006026c0bd406b80921e840b6925300b5018e315800100c6091428b80491b4e05b4000811480c70524024800100d61d04031814b24a6054c38993fb00f1054e024806b0e82052403180010399018e311951f23d6018c2e381cb02a60b840c841538c964bd20a4c153029221020a9c049090607e42f3414b809205b20a4c01302f504961148d7e82430b1c1648017186904462b9815a81a735b417b8e1c808b00fc44e861d047e168c0228051241e0f7c08e8da728ba150c06e80d3087e1cdc09081bd022a12c40f0843307fe05ea069c291008902b62249584814b0ccc2e9846d0e060cda027c0a5232e013c052c0cb015a21840a5822b0292550406984f7014a0dd42e58095024902b60a5822b02920da43eb80ad019651943ec81d101a645dc08840ad815a013e069814b045605240d581250416013c0e98161072a0442056c14b0e7e1f24115836907a20cf40a9839302c248841d780ac82a705240d5812502a6174c3ce817103fe08d4101867c84570c9c0a44229919e05ea097c1d5025d04c66bf82e71af501b60368130843701b42d540bb80da02ea08ac28d02290856036838681eb01b407a419d80da06720aac06d02a908460368a6a841b01b42c9420980da1112102c28d0d9d07f6036831e83f70a344974121851a04820fac06d055507ce14683b6826b0a3409a41e980da51220f1c06d136d078614683c683bf01b4aa141dd851a13420e7c28d1299072e146835c839301b447a41c580da247a0e0c06d260506f61468714836f0a3443f41b1851a07120d4c06d0b1d069e1468982833f01b43604191851a25220c6c28d102d062e0369392830f01b491b418580da297a0bfc28d0d11009e146802682e701b4510417180da28ea0b7c06d145d05860368a4a82b701b4529415980da289a0a9c06d1459052e0368a48829301b4539414180da285a097c06d142904b60368a6e824b01b4538411b80da294208bc06d14a904460368a1a81a701b453640cb80da295a056c06d14cd02160698afb05ba2bd2030c22d00c100e601c811f20261f7c13d88511e7501f60368085019501762ba83fd0879008646a8281015a043c02e8021048a547c27d83a9098a16a403e410faa6a47ac122405d89d60172056c059021d017602c88c9096e0fec27184db09420164056805d059e1d0c349829306fa3bda056c3f1042e136c25084b902224a1402c8021016e00f43a1894d02fe0a4c056411189721a0402380591fd212dc250810f048a17a43a18466821f14bc05b4105812a007a009c06d002503e61978331004903be024936281db129c04a40e980924032021c70300850396a578419115903863f08e1c8097012c02b823b1132110c4648bd880973bec20f8ca08027012402540119bd6103c6fb4007811e14ec00880490026001c31f9431007a00fc233400782f6004c20381f5012e4384102858f01c216ac44e8007097e03ac34b8a6a81c3076c02480c9216e45d423284470afa0b347fe80fa8023004c0ed801111b2052a06bc0491231025e04a8013009201440fa80d707be025c2de821704e2376c15f826c812f035c028889d012e012423080e101ca18fc028801302f6438407881cd116a16ec0e781e504dd) (ReplayFast.packedGroup 6 0x16ec6be82170025040e2128f3481df03bc016ccaf1bea016c016817b08ce10942068f35023a3c4a016c05b0046165c016827104021e2481187851ff6012423481111e3a40b42f78dc30cd23a9c1448103094e171479a4111889a05ec20c8f0681ef02a400f40ef81ae05ea05dc17b00f23cba003c007017503b600384b4803f001c00f40eb800e0672074c00702a902be00380ae81c7001c08840e1800e0c6206bc00707fd034e0039524818f001c38640c5800e0daa061c0071301026e003809a8163001ca2e40ad800e18ea055c0070e81029e003815a8147001c5c34097800e2e0204ac0070259023e0038b768107349c041841b1a3d020e04184a71a55020e25f80591a4d018e03c817a80ab001c339805502f611340a29541022501561f48041089a115c26381eb000e05ec0c281311126004e17b8060800b004c03380550009004e03180131dd60bb479e4013800e1ebc125801f02f6004c03dc653004501e621284211959018e003817b1bee004c0118653020a018c01f8bad003e13ec0874063912605ea017c06300ee132c01785ae80ef001c9c8867280c7018426581a10ce6107c20d85af028a2302030c06300c101ce329817a80c7018c7868673009a09040178cb480c701840228cb502f6103408e888480c33cf403080591e6501860bd86731e7a10940a28cb480a30f740284059884205ea029c6bb0246110c19f83c502ed01461878120809b001c2f34049800e05b2023c595204e214201acdf7084a3212018c1b9260d00be20c817a804736040118f3b094e0ad2011c031076637e40188f0b1b02008c798802f08363cea017c4a7005d00c66c08df9005e37e416f852d1db100be17b8f3e804737e46c082eb028a3bb2003c023000e0254253808f0d76197a011c0ab0129001e04a804d000e00c404785b900460fdc31e85a321c205ec09385c103f9008e2dc811d07ca09c48708023011e01243278033044e129c0bd802b035210340178f6d1c223dbc2a38f6a80630134870808f0ad200c40289341008e00d40398aef1fa60b2c07d4047800e023c0d58569009a008c024804680a3023c0d5804d00a2035c56a40518062019c0038271009a00cc1f280511dce106c03c4051809a014425e867280a3019c01983e5004601242334031800600c4003808f035615a40268023009200d4023cad5025621d4639876d0e12092201ac045009a3b9c27d9535090100c6047804d0062000c9a080730acd00c60d5804d21c2023c197833315aa2e0c7e984f10dbd001e026804721c2008c04780490c9e014402980670822001c04b803100c206942378b371fa60c94019803500b24b4c2f583a507461cf49989179088d018604790e100c100c604790e1008e01340288053012e001c014806700620186041817a8063008c024864f09aa06940ab803102fa0a1425e80eb01f60bbc17b803300b217c49198dd680a701342dc814d097e01343394051811e01349a090e1219201442a985b907ee047431e847d02f606a4070806102510146023800704c901360288095008e06ac02683a480a306ac04a808f07be008c0248051241e014c230843f023210cc4a54053811e197c023812b012a0134011804907ee022c93d405182f6023c02390e1012a013404285cb06420da4011804903ea08440708733077a1f4442c86c30d3e022c4a5402f823a02b2011d0e10046023c0178145053a02540228316805f00bc0bd82110436023c0d5807b01da1a5c777402f8046023c01e807700a60312011c047011e0254011802f268213bc0bd85cb064203bc0d5804d028655040428051074a0a24063839f0b06084c03181f50436084434b949280c703a40e780f7054a12b2028c08f0cbe008a017c02f00c60144534406381460252028c02f011e25ac226859c805f54c40bd808f005e06a410d8095094e0124a568423082a054422b819b21e6088a017c095011e0c742ce40238046018c02880b5005d0146011808f00a201042dc8fc7293d00be0118063014e01247768c9f0356193c0bf90e1010a00bc76f8457089a051c77481af036605ec04a80ef023254ac108821b03ea172c08e851923fa1b944e49492805f09c42ca802f25d20f9c2f88ee30fba3a64228902305123ba41e08edc814f422c05880c302fd014601180630c823ef402880230c82018c0d58553229e400c144816880c706ac03184408047023c011814d09f613fc0538063038207240698041097e062408a817a81a7023c2dc91eb226a1d5a053c023029a13ec3208fbd01c6029c02094a0814f07ec1f740238356023c0bd809500460c74870807b8352084419a81f4804716e408c80c7016a52848f5802300f5018e13a908a80a3030c0fd400780a2001a01ac0350b910166024864f00b2387c9748e1280b3012432787e1034a4ba40a940339dbe001664f814b000a05ec0198c9e807f087c022829e80673b9c21080451dd50016019817b02b201140698159008a00fc0028511089a194c20580a7089239e41128160807f194c25f803f008a087c205844d0892058402c9541026a35b41b382f7011e018c0be8e1a82c3029c6988f6b050619d20acc4bf007e01147bf8f75081611342248f6f1a6a3dec2a5808f0d7a35b40be954100c500ce25f8eef097605ec27d94dd02b235b4022863b00664adc17b80a682b3)) (q (ReplayFast.packedGroup 6 0x3caa0803b0926038a01dc00d001e009406381d706661e44a37842d04161a7c1f691fd011d0066199865b014a1c0c318863301e61b0a006c005018e003caa08b83004a075c0518735093601a4a7a8b4d16e2192c07380190086076c0068b7f091e2ca402680c9216e02ac5c4838916c22d9c93c851f1df6024c0af91dd241e09342188959026e03f200ccb71001a2dfc0518735091e075c4de8a9f138653c44ae8bd511c638bc40f881d019e027438086310fca413431c843107b211fc05c83ed071e011c215400f822e550408d80a7018e01340128333003200ec08b8333023613dc05380431dce032c0f1800f097a3de200cc00502de00640128333014e550408d803b810a082a01cc003004b2b9caa08ae1003e009406384f702e61a5ca7d402d85be32e2014c03b00720e5401e807d009200141e8802900de26fc016404980760e5403e8049094e00f43d740498ce600f601d8011005e00e400283950392129c062833928c21b4a01dc039007601d40a6403b827600ec07a913e80770ce401e8123206200ec263403d80720ce40f284a70306001406286d280730cf43398039072a0cf401e81c928c2079424c807d132900f601c88c9067a0e540e081c903ca465c1ed84a7017e0e1405681dd24a6030201dc457005d00e609d833d11aa0cf41e58707067a00e406f818701da092a01cc3c9035e0d947fe931880430964149401b800a00a406288be802b175c07b400d9712045c05180151706003454f8531003655745b0401b971200545c1800d153e149408b80a3223a19745b884310141003629a8167014600545c18735022e2e3400d8b71223a10ec836913902d61c443898495093a01b423f8b7923d60034278881f101205742bc8b52803714d40b380151706045c051801b0a2a1274aa28b788037028c31a81671712045c00a8b83092610c430787f3107e4ce40408b28802b028c08b933d16e2122c0bd400f8ba61a12003c17b000a001c057400b800a01ec057400780f63c22002c271000a002c00784fb09fe016c02480231bb6143401d8007113602ec00a830505aa19ea00ac00b09fe016c007804901ce1cdc0118007113602ec234850d05c60b7c7b184bf07a9001e007800b09fe016c6ed804909f609c4003812f007a09a400a808d00b9003e01c800b001e09c427d8021009207b44bb801b00d6117201ec12f04cd00ee0da8355025d00e600780050a4e00f401a400f84e201ac005803b094e526400d88ad0046003c25980b1021600e40ba807d083e52ba01dc01b005d008627f800a8037002c008c4bf09fe01e2005c00504e20044035804f007a002c010805f004e0224454801b008a0164a4c401b84e200440358023009e00f4002800b0042017c0138089115a165401d88a9001e0f9c3ed8ffb003606341758dd51bda106c2018dc329321aa4234908280bf00740d881c880430014008804f04e200f40c5800b027204fc17c802707de0084032853922ee017c0028271074e030c33b850a804304e4031802080bf0014138804f027e04e403280110a7200f400582f9004e04241f79177031e05d40c5848700d6008c1f2859500760f9c3ed87e30f1e1dcc08f84cd094e3ff4061931900be558414d83e3000635941038d7280cb00440278065004200ba032c271002201ac002804f007a04e409f82f907de008c007800b004e04240ba818b094e00e445680638b521bba027c06b009e0194253806329310196008806508ae3f5c03c4065809e01aca5788a9083a22b2027c063009e06840278271000a00440a680b3041a072403283c52236021c9a0946880cb09c4002801101660e92027c011000a02cc13881c917fe129c03186d2800b05ec221806b000a155c253842104b500c602081e903b6069a010c04500a9001603586d900ca01fc01084bf00090086032817b00d6008c12d865300fe0414755886304e2013c044818722ee12f4074845d004200c203fc14500690196253804f885200d2008c06b009e00440118ddb1ec601fc032867b05ae02ec44d82710a0a1bb41d1406580ca10dc03f851b24ca008c20d926a80ff00447b19265004601940f2807f24d619cc35c833d004a014c001407f80ca011481c81e50022376c0278437029e02f407d40658022376c02782712602048a027c06b10c50046138801110c601fc2d28132802301ac00884a7004649ac02782830105017e15381ac809f376c1388ffd10fa2324286802319e6013c02f9127098212dc06e851a80bf129c13883a5067a079419c805f0006024400f404f9192129c1388175013e0e9419e81e50672017c02780030c22007a008c0d300d619ec28680650022008c13880e080cb143433d802304e20194070c39d11360b5405d406583ca0504822401181e20ea40f282bd004619ec93580650d7e00941178011000503763a68df0802347ac0084065848a47ac03282830021034e37b926501ca229205dcde305063462058cdf104ee3a8a03cc44d00aa0384024403582f602c4a528079017600d425f801318d902ee05894a500f205ec21284bf034101e60bd80b100f2166405d40b182f6040c056804d01de087c2d180b1023a038406980dd089210ec0c080eb0059040e27f817b0b3a04740e18f11081a32b2077d4a5094e00ba016c05b1bea32bc01680ef0d4e05ec08180490372) (q (ReplayFast.packedGroup 5 0x142c20f88a2803712fc00bc0070245004e003800918f20b7c65d4011800e002463e400d800e00240168c76800f001c296800d000e00d400485af034208c407b400d801a001c01a80090ea50036006852d000d00360038029000e0034221806b003500360038009001a12fc98b84c10b62022a006c673000200340028007006a002419f802b03b200943c2878f05fa001c01a80090b5e06845eb827e801b003400380350012092c1238013002200cc990801d00624c8400b830f2562000401088c9043900ce0038029806a0152009c00d000e00d4004824b0002004c00dc4c1016d004e221800d800e00d42968055000e00d4004824b048e0c3c000821f000a00ac01287851ff2003400380350012092c123830f00020f742b78107052a0aa418982a7017a079c061400d873a00341a08023002635a45f08cea801b0d3c1a44007800e00bc253800c803300242178242801b00247c382f101fd001e004802f000e129ca4d4007805e006425e800701325374006801b06724ac200dc3930051003606188c9258e0c8425384ef0d064e6c1b48143027a0c1427d80cd003609540068003003e026c94d81c480374e6c0048247132a15bc46883d6800f00bc00c8033097a129c003868327360f0c0c993170672230c00d40078d06001425393170012087c1238ff507ba1f840034033897a1a0c9cd93170fea022a00cc02f094e002407f82eb1b9d002600c80090a5a12fc01a819700b21b4a004c019006a015400c8033001100e603583dd067a010c1cf400980d600d4004802300c2068400988c10d7233ac092830a8067051401c801900ce0f94019852d0219006600c802f094e051400280090fc2211c7824019800a00243f080188073225c16982eb1ad5006603384a30065002610f8019001201240068569065e35b41788edd0ce62ffc44b401980d6002410f8049001a001401d82950072011c1978eea8013013c01d803d0032012409f8139043e012c021800880970004028400980020a64091839f05d20d5c4648008807b015c10f801901aa0124616803d054e121c1cd807105b10066190821f00920034002803f0076019c30680af0032094497987d10f32013c10182370b960e940258ef0809f000c25380768093087c02480db008b011403a4049843e15a4026800300ae01d44c586d2808f087c062403d827e00f400c4045827e00f619c931b1192014a01dc21f07c200e610f804c806b011401a402581a2080200cc005001e013406280431dd5003e07c800d818e0134aa08025000a003c00691bb066600ec04b89b1136a1244034803904061ecc3cd879910ba210c00c86568077) (ReplayFast.packedGroup 4 0xaa0800502f6035c001800b009a000407b80a9002a0254034800d0011000e005804d0002001c07b800b001e0134001804503dd00360a2800b009a000400680f7083600fc008400b8016129c0058035005d002e009800100160024a528427097e0032005c0130002002c25f80590019002e0e3800a802700bc02a8123088600e4005c673000e002c2968011049600047e8841b021e13ec006400b911e002a000c0011bed00460008de8801b00046f9400b80023542004c0011909001e6f2800180d6000400b84a7000e002400583cd04620c22000c001003e008c039800a80030024000801904950006000800b800e048c25386d280030cf4000800705b1000600e800d0002002c0bd400d8036005c25c80090b96091c00380210082115c2268289016a0034107802720d616d2006c4b90b22172c00080050012003416f8125004a00440098c6b18f631d496a88050cf1009625c80090b96091c2098028801b001410f8007001200940088c6f196e003401b8148804b001c0118e971d9e04040bd40218036005c0048001052a008412c84c10b620e7a010c01700420b7c004801b002e12e42e58025048d00a621389711b5500962e5800912e22642010c4c1000a087c004802b10061e2c00380051a3235ac06c8ed48037006c00ec009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29822 : (runProg 6 (evenMask 217) (s29822,get4 s29822 0) p29822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h74 h76 h82 h88 h90 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29822 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z4722 u124 124),Z887,Z887⟩,⟨(R u36 Z1819 36),(R Z6322 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2743 113),(R Z7217 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3911,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1094,(R Z5072 u126 126),Z1094,Z1094⟩,⟨(R u36 Z2035 36),(R Z6748 u82 82),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2946 113),Z7340,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4224,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1355,(R Z5309 u126 126),Z1355,Z1355⟩,⟨Z2295,(R Z6912 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,(R Z4466 u126 126),Z691,Z691⟩,⟨(R u26 Z1512 26),Z5747,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2536 113),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,Z7687,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z972,Z4773,Z972,Z972⟩,⟨(R u36 Z1835 36),(R (R Z6390 u24 24) u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2783,(R Z7237 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R Z269 u38 38),Z4000,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1150 u24 24),(R Z5147 u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2113 106),(R (R Z6795 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3024 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4268,Z512,Z512⟩,⟨Z1394,Z5365,Z1394,Z1394⟩,⟨Z2352,(R (R Z6950 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u127 Z3262 127),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4510 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1550 u126 126),(R (R Z5862 u124 124) u126 126),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u113 Z2569 113),(R (R Z7121 u74 74) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3521,Z7725,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,Z4827,Z1016,Z1016⟩,⟨(R u102 Z1905 102),Z6580,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2841 127),(R Z7271 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4044 u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1273,Z5196,Z1273,Z1273⟩,⟨(R u106 Z2179 106),Z6826,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3092,Z7459,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z609 76),(R Z4312 u126 126),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1447,(R Z5413 u124 124),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7017 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7567,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4548 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1631 u24 24),(R Z6004 u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),(R Z7175 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,Z7788,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1059,(R Z4882 u126 126),Z1059,Z1059⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6717 u24 24) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2896,(R (R Z7307 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z341 79),Z4168,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1297 26),Z5264,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2229,(R Z6864 u104 104),Z2229,Z2229⟩,⟨(R Z3175 u126 126),(R (R Z7503 u24 24) u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4422,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,(R Z5661 u124 124),Z1495,Z1495⟩,⟨(R Z2505 u104 104),(R (R Z7050 u74 74) u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3392,Z7634,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z788 79),Z4682,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6162 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u124 124),(R Z7199 u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z4730 u124 124) u126 126),Z941,Z941⟩,⟨(R u36 Z1823 36),(R (R Z6356 u24 24) u88 88),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2753,(R Z7223 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3959,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1110,Z5083,Z1110,Z1110⟩,⟨Z2039,(R Z6752 u82 82),Z2039,Z2039⟩,⟨(R u113 Z2955 113),Z7350,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4242,Z406,Z406⟩,⟨Z1363,Z5323,Z1363,Z1363⟩,⟨Z2318,Z6920,Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z705,Z4482,Z705,Z705⟩,⟨Z1516,(R (R Z5752 u124 124) u126 126),Z1516,Z1516⟩,⟨(R u113 Z2540 113),(R Z7098 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R Z7698 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,Z4781,Z979,Z979⟩,⟨(R u36 Z1839 36),(R (R Z6400 u24 24) u88 88),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u102 Z2795 102),(R Z7244 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z273 u38 38),Z4008,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1168,Z5179,Z1168,Z1168⟩,⟨Z2122,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4284,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1399,(R Z5371 u124 124),Z1399,Z1399⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6955 u24 24) u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3266 63),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4530,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5868 u124 124) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7136 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,(R Z7734 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1020 u82 82),(R Z4837 u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u102 Z1955 102),Z6608,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),(R (R Z7277 u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4124,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1283 u90 90),Z5203,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z6832 u104 104),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z3096,(R (R Z7489 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4326,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1469,(R (R Z5417 u124 124) u126 126),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7029,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3322,Z7577,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z755 79),Z4628,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1653 u88 88),(R Z6074 u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2645,(R (R Z7181 u82 82) u104 104),Z2645,Z2645⟩,⟨Z3596,(R Z7827 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3874,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1071,Z4898,Z1071,Z1071⟩,⟨Z1977,(R (R Z6731 u74 74) u82 82),Z1977,Z1977⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7313 u24 24) u88 88) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z349,Z4178,Z349,Z349⟩,⟨(R u26 Z1301 26),Z5288,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2238,(R (R Z6884 u74 74) u82 82),Z2238,Z2238⟩,⟨Z3196,(R (R Z7508 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),Z4438,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R Z5704 u126 126),Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,Z7649,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z792 79),Z4694,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6184 u82 82),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R (R Z7205 u24 24) u82 82) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z4757,Z952,Z952⟩,⟨(R u36 Z1827 36),(R (R Z6364 u24 24) u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2768,(R Z7229 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3978,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5087 u126 126),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u36 Z2049 36),(R (R Z6765 u24 24) u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2965,Z7392,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4247 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5348,Z1370,Z1370⟩,⟨Z2340,Z6936,Z2340,Z2340⟩,⟨(R u127 Z3253 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4494,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1520,(R Z5833 u124 124),Z1520,Z1520⟩,⟨(R u49 Z2545 49),(R Z7106 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3501,Z7710,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z4791,Z986,Z986⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z7256 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z281,Z4028,Z281,Z281⟩,⟨(R Z1177 u88 88),Z5187,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2164 106),(R (R Z6803 u24 24) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 Z3061 127),Z7423,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4296,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1407 26),(R Z5396 u126 126),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6973,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3270 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4537,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5960 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2608 49),(R (R Z7154 u74 74) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3543,(R Z7749 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,Z4855,Z1037,Z1037⟩,⟨(R u102 Z1959 102),(R Z6636 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2860,(R Z7284 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z4138,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1289 26),(R Z5207 u126 126),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2197,Z6838,Z2197,Z2197⟩,⟨(R u63 Z3127 63),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4350,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1479,Z5604,Z1479,Z1479⟩,⟨Z2475,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z2475,Z2475⟩,⟨Z3326,Z7596,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),Z4638,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),(R (R (R Z6116 u24 24) u74 74) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2664 36),(R Z7186 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3616⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3879,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1076,(R Z4902 u126 126),Z1076,Z1076⟩,⟨Z2015,(R Z6736 u74 74),Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R (R Z7319 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4186 u126 126),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u26 Z1305 26),Z5300,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u36 Z2247 36),(R Z6901 u82 82),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3200,(R (R Z7512 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4450,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R Z5730 u124 124),Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,Z7664,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4704 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R Z6216 u82 82),Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,(R Z4766 u124 124),Z966,Z966⟩,⟨(R u36 Z1831 36),(R (R Z6380 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2777 u38 38),(R Z7233 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z247,Z3986,Z247,Z247⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5136 u124 124),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2107 u42 42),Z6782,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u26 Z2983 26),(R (R Z7399 u24 24) u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z455 u74 74),Z4254,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1388,Z5352,Z1388,Z1388⟩,⟨Z2345,(R (R Z6946 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u74 74),Z4502,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1540,(R Z5855 u124 124),Z1540,Z1540⟩,⟨(R u49 Z2549 49),(R (R Z7111 u74 74) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3510,(R Z7716 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z996 u24 24),(R Z4797 u124 124),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z1896 u38 38),Z6492,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),(R Z7263 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z285,Z4036,Z285,Z285⟩,⟨Z1235,(R Z5191 u126 126),Z1235,Z1235⟩,⟨(R u106 Z2170 106),(R Z6811 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3085,Z7441,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z599 76),Z4304,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1426 76),Z5408,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2389 102),Z6987,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3274 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4542,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1627 u24 24),(R (R Z5976 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2622 113),(R Z7166 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,Z7767,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1051,Z4878,Z1051,Z1051⟩,⟨(R u102 Z1969 102),Z6672,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2883 u24 24),(R Z7289 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z4148,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1293 26),Z5244,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2214,Z6845,Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4362 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,Z5639,Z1483,Z1483⟩,⟨(R Z2501 u104 104),(R (R Z7044 u74 74) u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3372,Z7624,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z768 15),(R Z4646 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6126 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,(R Z7191 u82 82),Z2669,Z2669⟩,Z3620⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1084,Z5068,Z1084,Z1084⟩,⟨(R Z2025 u104 104),(R Z6742 u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),Z7334,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z380,Z4202,Z380,Z380⟩,⟨(R u26 Z1310 26),(R Z5305 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u106 Z2269 106),(R Z6906 u82 82),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3232 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z684,Z4458,Z684,Z684⟩,⟨Z1508,(R Z5741 u124 124),Z1508,Z1508⟩,⟨(R u113 Z2532 113),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,Z7682,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4714 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),Z6260,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2732 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z4724 u124 124),Z917,Z917⟩,⟨(R u36 Z1820 36),(R Z6324 u104 104),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2744 113),(R Z7218 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3927,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1095,Z5073,Z1095,Z1095⟩,⟨(R u36 Z2036 36),(R Z6749 u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2947 113),Z7341,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4234,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1356,(R Z5310 u124 124),Z1356,Z1356⟩,⟨Z2300,(R Z6914 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z692,(R Z4468 u126 126),Z692,Z692⟩,⟨(R u26 Z1513 26),(R Z5748 u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2537 113),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,Z7688,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z4776,Z973,Z973⟩,⟨(R u36 Z1836 36),(R (R Z6392 u24 24) u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u102 Z2789 102),(R Z7239 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z270 u38 38),Z4002,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),Z5168,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z6796 u24 24) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4270,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1395 26),Z5367,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2358,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4512 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5863,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2570 113),(R Z7123 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,Z7727,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3828,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4830,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1906 102),Z6584,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2846 127),(R (R Z7272 u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z290,(R Z4046 u126 126),Z290,Z290⟩,⟨Z1274,Z5197,Z1274,Z1274⟩,⟨(R u106 Z2183 106),Z6828,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3093,(R Z7469 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z610 76),Z4318,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1452,(R Z5414 u126 126),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7018 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7571 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R Z4550 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1644,Z6008,Z1644,Z1644⟩,⟨(R u113 Z2634 113),(R Z7176 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,Z7792,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1063,(R Z4893 u126 126),Z1063,Z1063⟩,⟨(R (R u102 Z1974 102) u104 104),Z6720,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2907 u88 88),(R (R Z7308 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),Z4170,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1298 26),Z5265,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2230,(R Z6866 u104 104),Z2230,Z2230⟩,⟨Z3185,(R (R Z7504 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z646 79),Z4424,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,(R Z5662 u126 126),Z1496,Z1496⟩,⟨(R u49 Z2510 49),(R (R Z7052 u74 74) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3393,(R Z7636 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4686 u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6168 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2696 u100 100),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z4732 u124 124) u126 126),Z943,Z943⟩,⟨(R u36 Z1824 36),(R (R Z6358 u24 24) u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2755,(R Z7224 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),Z3963,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1111,Z5084,Z1111,Z1111⟩,⟨Z2040,(R Z6753 u82 82),Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z7352,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4244,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,Z5324,Z1364,Z1364⟩,⟨Z2319,Z6929,Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z707,Z4484,Z707,Z707⟩,⟨(R u26 Z1517 26),Z5824,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2542 49),(R (R Z7100 u74 74) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,Z7702,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R Z4782 u124 124),Z980,Z980⟩,⟨(R u36 Z1841 36),Z6402,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u102 Z2798 102),(R Z7245 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z275,Z4018,Z275,Z275⟩,⟨Z1171,(R Z5181 u124 124),Z1171,Z1171⟩,⟨Z2125,(R (R Z6800 u24 24) u88 88),Z2125,Z2125⟩,⟨Z3042,(R (R Z7409 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4290,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,(R Z5372 u126 126),Z1401,Z1401⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6956 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4532,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5869 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z7140 u74 74),Z2594,Z2594⟩,⟨Z3538,Z7736,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4848 u126 126),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1956 102),Z6612,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2852 127),(R Z7278 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z294,Z4126,Z294,Z294⟩,⟨(R Z1285 u90 90),Z5204,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6834,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3097,(R (R Z7490 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4328,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1470,Z5460,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7031,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,(R Z7581 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),Z4630,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1654 u88 88),(R (R Z6104 u74 74) u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2647,(R Z7183 u82 82),Z2647,Z2647⟩,⟨Z3613,(R Z7831 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3875,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1072,(R Z4899 u124 124),Z1072,Z1072⟩,⟨Z1978,(R Z6733 u74 74),Z1978,Z1978⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7315 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z4180,Z353,Z353⟩,⟨(R u26 Z1302 26),Z5289,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2240,(R (R (R Z6887 u24 24) u74 74) u88 88),Z2240,Z2240⟩,⟨Z3197,(R (R Z7509 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),Z4440,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1501 26),(R (R Z5707 u124 124) u126 126),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2525 113),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,Z7656,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z793 79),Z4696,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6196 u82 82),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2700,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2700,Z2700⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z4763,Z960,Z960⟩,⟨(R u36 Z1828 36),(R (R Z6366 u24 24) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2771,(R Z7230 u82 82),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z238 65),Z3980,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5100 u124 124),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2050,Z6767,Z2050,Z2050⟩,⟨(R u26 Z2969 26),Z7395,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4248 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z5349,Z1371,Z1371⟩,⟨Z2342,Z6937,Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4496,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1528,(R Z5834 u126 126),Z1528,Z1528⟩,⟨(R u49 Z2546 49),(R Z7107 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3506,(R Z7713 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z4793,Z990,Z990⟩,⟨Z1886,Z6432,Z1886,Z1886⟩,⟨(R u63 Z2811 63),(R Z7257 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4030,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1179 u88 88),(R Z5188 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2165 106),(R (R Z6804 u24 24) u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3062 127),Z7433,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4298,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1409 26),Z5404,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u106 Z2381 106),Z6979,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3271 63),(R (R Z7560 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4538,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5964 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),(R (R Z7157 u74 74) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3563,(R Z7751 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3856,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,Z4856,Z1038,Z1038⟩,⟨(R u102 Z1960 102),(R Z6638 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2871,(R Z7285 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),Z4140,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1290 26),(R Z5220 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2205,Z6839,Z2205,Z2205⟩,⟨(R u63 Z3128 63),(R (R Z7496 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z4354,Z618,Z618⟩,⟨Z1480,(R Z5606 u124 124),Z1480,Z1480⟩,⟨Z2477,(R (R Z7040 u74 74) u82 82),Z2477,Z2477⟩,⟨Z3327,Z7604,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z762 15),Z4640,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1659,(R Z6118 u74 74),Z1659,Z1659⟩,⟨Z2665,(R Z7187 u82 82),Z2665,Z2665⟩,Z3617⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3880,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1081,(R (R Z4903 u124 124) u126 126),Z1081,Z1081⟩,⟨Z2016,(R Z6737 u74 74),Z2016,Z2016⟩,⟨(R u49 Z2926 49),Z7321,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4188 u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1306 26),(R Z5301 u124 124),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2248,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2248,Z2248⟩,⟨Z3201,(R (R Z7513 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z669,Z4452,Z669,Z669⟩,⟨(R u26 Z1505 26),(R Z5731 u126 126),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2529 113),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,Z7666,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4706 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1810,(R Z6232 u82 82),Z1810,Z1810⟩,⟨(R u49 Z2719 49),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R Z4767 u126 126),Z967,Z967⟩,⟨(R u36 Z1832 36),(R (R Z6382 u24 24) u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2778 u38 38),(R Z7234 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z249,Z3988,Z249,Z249⟩,⟨Z1129,(R Z5137 u126 126),Z1129,Z1129⟩,⟨(R Z2108 u42 42),(R Z6786 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2986 u42 42),(R (R Z7400 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u26 Z465 26),Z4262,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1390,Z5360,Z1390,Z1390⟩,⟨Z2347,(R (R Z6947 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4504,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1547 u90 90),Z5857,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2550 49),(R Z7114 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3512,(R Z7717 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,(R Z4798 u126 126),Z1004,Z1004⟩,⟨(R u102 Z1899 102),Z6536,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2834 127),(R Z7264 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4038,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1236 26),(R (R Z5192 u124 124) u126 126),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u106 Z2173 106),Z6812,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3086,Z7442,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z600 76),(R Z4306 u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1428 76),Z5409,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6989,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3298 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4544,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1628 u24 24),Z5980,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2623 113),(R Z7167 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3578,(R Z7777 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1052,Z4879,Z1052,Z1052⟩,⟨(R u102 Z1970 102),(R Z6713 u74 74),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2884 u24 24),(R Z7290 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z4158,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1294 26),(R Z5245 u124 124),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2217,(R Z6849 u104 104),Z2217,Z2217⟩,⟨(R u127 Z3164 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4364 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,(R Z5648 u124 124),Z1490,Z1490⟩,⟨(R Z2502 u104 104),(R (R Z7045 u74 74) u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3375,Z7626,Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4648 u126 126),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6136 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,(R Z7192 u82 82),Z2680,Z2680⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1085,Z5069,Z1085,Z1085⟩,⟨(R Z2027 u104 104),(R Z6744 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2935,Z7335,Z2935,Z2935⟩⟩,⟨⟨Z390,Z4204,Z390,Z390⟩,⟨(R u26 Z1311 26),(R Z5306 u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z6907 u82 82),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u63 Z3233 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,Z4460,Z688,Z688⟩,⟨Z1509,(R Z5742 u126 126),Z1509,Z1509⟩,⟨(R u113 Z2533 113),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,Z7684,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4716 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),(R Z6268 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2733 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3704,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R Z4726 u126 126),Z922,Z922⟩,⟨(R u36 Z1821 36),(R (R Z6350 u24 24) u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2745 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3931,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,Z5075,Z1096,Z1096⟩,⟨(R u36 Z2037 36),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2952 113),Z7342,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4238,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1357,(R Z5311 u126 126),Z1357,Z1357⟩,⟨Z2303,(R Z6916 u82 82),Z2303,Z2303⟩,⟨(R u63 Z3247 63),(R (R Z7526 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,Z4470,Z694,Z694⟩,⟨Z1514,(R Z5749 u126 126),Z1514,Z1514⟩,⟨(R u113 Z2538 113),(R Z7096 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,(R Z7690 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z4778,Z974,Z974⟩,⟨(R u36 Z1837 36),(R (R Z6394 u24 24) u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 Z2791 102),(R (R Z7241 u82 82) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z271 u38 38),Z4004,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1154 u24 24),Z5169,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2116 106),(R (R Z6797 u24 24) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3031 63),(R (R Z7406 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4272,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1396 26),Z5369,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2364,(R (R Z6953 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3264,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),Z4522,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5864 u124 124),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2572 113),(R Z7124 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3525,Z7729,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R (R Z1018 u82 82) u88 88),Z4834,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1907 102),(R Z6602 u104 104),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2847 127),(R (R Z7273 u82 82) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4048 u126 126),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1280,Z5200,Z1280,Z1280⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6829,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨Z3094,(R Z7472 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z611 76),Z4320,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1464,(R Z5415 u124 124),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7020 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,Z7574,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),(R Z4552 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1645,Z6012,Z1645,Z1645⟩,⟨(R u113 Z2635 113),(R Z7177 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3594,Z7795,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨Z1069,Z4894,Z1069,Z1069⟩,⟨(R u102 Z1975 102),Z6727,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7309 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z4174,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1299 26),(R Z5266 u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2236,Z6875,Z2236,Z2236⟩,⟨Z3194,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),Z4426,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z5699,Z1497,Z1497⟩,⟨(R u49 Z2514 49),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,Z7640,Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4688 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1712,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1712,Z1712⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R (R Z7203 u24 24) u82 82) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,Z4751,Z948,Z948⟩,⟨(R u36 Z1825 36),(R (R Z6359 u24 24) u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2762,(R Z7226 u82 82),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),(R Z3966 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1112,Z5085,Z1112,Z1112⟩,⟨(R u36 Z2047 36),(R Z6761 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2958 113),(R Z7378 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4245 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z5341,Z1366,Z1366⟩,⟨Z2327,(R (R Z6932 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z711,Z4490,Z711,Z711⟩,⟨(R u26 Z1518 26),Z5828,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2543 49),(R Z7102 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,Z7703,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,(R Z4783 u126 126),Z984,Z984⟩,⟨(R u36 Z1843 36),Z6406,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2801 u126 126),(R Z7247 u82 82),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨Z276,Z4020,Z276,Z276⟩,⟨Z1174,Z5184,Z1174,Z1174⟩,⟨Z2135,(R (R Z6801 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4292,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1403,Z5393,Z1403,Z1403⟩,⟨(R u106 Z2375 106),(R (R Z6957 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3268 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4534,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5870 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7142 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z7738,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3837,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1023,Z4851,Z1023,Z1023⟩,⟨(R u102 Z1957 102),(R Z6630 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2855,(R Z7282 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z300,Z4128,Z300,Z300⟩,⟨(R Z1286 u90 90),Z5205,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6835,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨Z3124,(R (R Z7491 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4338,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1471,(R Z5462 u124 124),Z1471,Z1471⟩,⟨Z2454,Z7034,Z2454,Z2454⟩,⟨Z3324,Z7584,Z3324,Z3324⟩⟩,⟨⟨Z758,Z4634,Z758,Z758⟩,⟨Z1655,(R Z6110 u74 74),Z1655,Z1655⟩,⟨(R u36 Z2653 36),(R Z7184 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3614,Z7852,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3876,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1074,(R Z4900 u126 126),Z1074,Z1074⟩,⟨Z2001,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2001,Z2001⟩,⟨Z2912,(R (R Z7316 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z366,(R Z4182 u124 124),Z366,Z366⟩,⟨(R u26 Z1303 26),(R Z5290 u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2241,(R (R Z6894 u74 74) u104 104),Z2241,Z2241⟩,⟨Z3198,(R (R Z7510 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),Z4446,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,Z5728,Z1502,Z1502⟩,⟨(R u113 Z2526 113),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3415,Z7658,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z794 79),Z4698,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1765,(R Z6200 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2701 49),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3746,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z964,Z4764,Z964,Z964⟩,⟨(R u36 Z1829 36),(R (R Z6368 u24 24) u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2774 u38 38),(R (R Z7231 u82 82) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3982,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5127,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2083,Z6776,Z2083,Z2083⟩,⟨(R u26 Z2972 26),Z7396,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4250 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z5350 u124 124),Z1375,Z1375⟩,⟨Z2343,(R Z6939 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z720 u74 74),Z4498,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1529,(R Z5835 u124 124),Z1529,Z1529⟩,⟨(R u49 Z2547 49),(R Z7108 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3508,(R Z7714 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u24 24),Z4795,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z1893 u38 38),Z6442,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),(R Z7259 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z283 102),Z4032,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1180 u88 88),(R Z5189 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2167 106),(R (R Z6805 u24 24) u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3063 127),(R Z7437 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4300,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,Z5405,Z1412,Z1412⟩,⟨(R u102 Z2383 102),Z6981,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3272 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4539,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5968,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z7163 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7753 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R Z4857 u124 124),Z1046,Z1046⟩,⟨(R u102 Z1967 102),(R Z6648 u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2881 u24 24),(R Z7286 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1291 26),Z5236,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2211,(R Z6841 u104 104),Z2211,Z2211⟩,⟨(R u63 Z3140 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4356,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,(R Z5607 u126 126),Z1481,Z1481⟩,⟨Z2478,(R (R Z7041 u74 74) u82 82),Z2478,Z2478⟩,⟨Z3328,(R Z7617 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z766 15),(R Z4642 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6120 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2666 36),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3618⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3881,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1082,Z5057,Z1082,Z1082⟩,⟨Z2022,(R Z6740 u74 74),Z2022,Z2022⟩,⟨(R u49 Z2927 49),Z7331,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z378 u24 24),Z4190,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1307 26),Z5303,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u36 Z2250 36),(R Z6904 u82 82),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3202,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨(R u26 Z1506 26),Z5739,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2530 113),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7672 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4710,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1811,(R (R Z6238 u24 24) u88 88),Z1811,Z1811⟩,⟨(R u113 Z2727 113),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z4768,Z969,Z969⟩,⟨(R u36 Z1833 36),(R (R Z6384 u24 24) u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2779 u38 38),(R Z7235 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z258,Z3990,Z258,Z258⟩,⟨Z1141,Z5144,Z1141,Z1141⟩,⟨(R u106 Z2110 106),(R (R Z6793 u24 24) u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z7401 u24 24) u88 88),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u26 Z476 26),Z4264,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1392,(R Z5361 u124 124),Z1392,Z1392⟩,⟨Z2348,(R (R Z6948 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4506 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z5859 u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2551 49),(R Z7115 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3515,Z7723,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z4805,Z1005,Z1005⟩,⟨(R u102 Z1900 102),Z6552,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2837 127),(R (R Z7265 u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z287,Z4040,Z287,Z287⟩,⟨(R u26 Z1241 26),Z5193,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u106 Z2174 106),Z6816,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3087,Z7443,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z601 76),(R Z4308 u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1437 76),(R Z5411 u126 126),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6999,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3299 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4545 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,Z5992,Z1629,Z1629⟩,⟨(R u113 Z2624 113),(R Z7171 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3579,(R Z7779 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,Z4880,Z1057,Z1057⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6714 u82 82),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2885 u24 24),(R Z7291 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z4160,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1295 26),Z5255,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2223,Z6851,Z2223,Z2223⟩,⟨(R u127 Z3165 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4366 u126 126),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1492,(R Z5649 u126 126),Z1492,Z1492⟩,⟨Z2503,(R (R (R Z7046 u74 74) u82 82) u104 104),Z2503,Z2503⟩,⟨Z3378,Z7627,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z786 79),Z4678,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6144 u74 74) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2686,(R Z7193 u82 82),Z2686,Z2686⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3895,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1086,Z5070,Z1086,Z1086⟩,⟨(R Z2028 u104 104),(R Z6746 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),Z7338,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4206,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1341,Z5307,Z1341,Z1341⟩,⟨(R u76 Z2275 76),(R Z6908 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3234 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,(R Z4462 u124 124),Z689,Z689⟩,⟨Z1510,Z5743,Z1510,Z1510⟩,⟨(R u113 Z2534 113),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,Z7685,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4718 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z6294 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),(R Z7215 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z4728 u126 126),Z940,Z940⟩,⟨(R u36 Z1822 36),(R (R Z6352 u24 24) u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2750,(R Z7222 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3943,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1100 u24 24),Z5077,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2038,(R Z6751 u82 82),Z2038,Z2038⟩,⟨(R u113 Z2953 113),Z7349,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4240,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1361,(R (R Z5312 u124 124) u126 126),Z1361,Z1361⟩,⟨Z2304,(R (R Z6918 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u127 Z3248 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4472,Z695,Z695⟩,⟨Z1515,(R Z5750 u124 124),Z1515,Z1515⟩,⟨(R u113 Z2539 113),(R Z7097 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3489,Z7694,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,Z4780,Z978,Z978⟩,⟨(R u36 Z1838 36),(R (R Z6398 u24 24) u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2792,(R Z7243 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R Z272 u38 38),Z4006,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1167,(R Z5170 u124 124),Z1167,Z1167⟩,⟨(R u106 Z2119 106),(R (R Z6798 u24 24) u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3036 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4282,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1398 26),Z5370,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6954 u24 24) u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3265 63),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4524,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5867 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),(R Z7127 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3528,Z7731,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4836 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1923,(R Z6604 u104 104),Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R Z7276 u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4122,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1282 u90 90),Z5202,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6830,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨Z3095,Z7486,Z3095,Z3095⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4322,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1465,(R Z5416 u126 126),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7027,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,Z7575,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z754 79),Z4626,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1648,(R (R Z6046 u24 24) u88 88),Z1648,Z1648⟩,⟨(R u113 Z2636 113),(R Z7179 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,(R Z7824 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z1070,(R Z4897 u126 126),Z1070,Z1070⟩,⟨(R (R u102 Z1976 102) u104 104),Z6728,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7310 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z4176,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1300 26),(R Z5267 u126 126),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2237,Z6881,Z2237,Z2237⟩,⟨Z3195,(R (R Z7507 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),Z4428,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z5700 u124 124),Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z7065 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,Z7642,Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4692 u126 126),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R (R Z7204 u24 24) u82 82) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,Z4752,Z949,Z949⟩,⟨(R u36 Z1826 36),(R (R Z6362 u24 24) u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2764,(R Z7227 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),(R Z3971 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1122,(R Z5086 u124 124),Z1122,Z1122⟩,⟨(R u36 Z2048 36),(R Z6763 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2961,Z7389,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R Z4246 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5344,Z1369,Z1369⟩,⟨Z2339,Z6935,Z2339,Z2339⟩,⟨(R u127 Z3252 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,Z4492,Z717,Z717⟩,⟨(R u26 Z1519 26),Z5832,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2544 49),(R Z7104 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,Z7704,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z4788,Z985,Z985⟩,⟨(R u36 Z1844 36),Z6412,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2806,(R Z7255 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u102 Z277 102),Z4026,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1176 u88 88),(R Z5185 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2163 106),(R (R Z6802 u24 24) u88 88),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u127 Z3057 127),Z7412,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4294,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1405 26),(R Z5395 u124 124),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u102 Z2376 102),(R (R Z6958 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3269 63),(R (R Z7558 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4536,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5871 u124 124) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7144 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,Z7740,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1025,Z4854,Z1025,Z1025⟩,⟨(R u102 Z1958 102),(R Z6632 u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2859,(R Z7283 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z4130,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1287,(R Z5206 u124 124),Z1287,Z1287⟩,⟨Z2191,Z6836,Z2191,Z2191⟩,⟨(R u63 Z3125 63),(R (R Z7493 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4348,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1478,Z5484,Z1478,Z1478⟩,⟨Z2465,(R (R Z7037 u74 74) u82 82),Z2465,Z2465⟩,⟨Z3325,Z7587,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),Z4636,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1656 u88 88),(R (R (R Z6114 u24 24) u74 74) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u36 Z2659 36),(R Z7185 u82 82),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3615⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3878,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1075,(R Z4901 u124 124),Z1075,Z1075⟩,⟨Z2002,(R Z6735 u74 74),Z2002,Z2002⟩,⟨(R u49 Z2914 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z375,(R Z4184 u124 124),Z375,Z375⟩,⟨(R u26 Z1304 26),Z5299,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2242,(R Z6896 u74 74),Z2242,Z2242⟩,⟨Z3199,(R (R Z7511 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4448,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z5729,Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,Z7659,Z3417,Z3417⟩⟩,⟨⟨Z811,Z4700,Z811,Z811⟩,⟨(R u36 Z1770 36),(R Z6212 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2706 49),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3747,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z965,Z4765,Z965,Z965⟩,⟨(R u36 Z1830 36),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2776 u38 38),(R Z7232 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z244,Z3984,Z244,Z244⟩,⟨(R Z1127 u82 82),Z5134,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R Z2105 u42 42),(R (R Z6779 u24 24) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u26 Z2978 26),(R (R Z7398 u24 24) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4252 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z5351 u126 126),Z1376,Z1376⟩,⟨Z2344,Z6943,Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z721,Z4500,Z721,Z721⟩,⟨Z1534,Z5853,Z1534,Z1534⟩,⟨(R u49 Z2548 49),(R Z7109 u74 74),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3509,(R Z7715 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z995 u24 24),Z4796,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1894 u38 38),Z6448,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),(R Z7262 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z284,Z4034,Z284,Z284⟩,⟨Z1181,(R Z5190 u124 124),Z1181,Z1181⟩,⟨(R u106 Z2168 106),Z6810,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3068 u124 124),Z7440,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4302,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1425,(R Z5406 u124 124),Z1425,Z1425⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6985 u104 104),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3273 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4540,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1606,(R (R Z5974 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2621 113),(R Z7164 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3574,Z7764,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,(R Z4858 u126 126),Z1048,Z1048⟩,⟨(R u102 Z1968 102),Z6656,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2882 u24 24),(R Z7287 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z4146,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1292 26),Z5243,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2212,Z6843,Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4358,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,Z5628,Z1482,Z1482⟩,⟨Z2479,(R (R Z7043 u74 74) u82 82),Z2479,Z2479⟩,⟨Z3352,Z7623,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z767 15),(R Z4644 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6122 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2667 36),(R Z7190 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3619⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3884,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1083,Z5062,Z1083,Z1083⟩,⟨(R Z2024 u104 104),(R (R Z6741 u74 74) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2930 49),Z7332,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z379 u24 24),Z4192,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1308 26),Z5304,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u36 Z2259 36),(R Z6905 u82 82),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3203,(R (R Z7517 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z678,Z4456,Z678,Z678⟩,⟨(R u26 Z1507 26),Z5740,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2531 113),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,Z7679,Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4712,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),(R (R Z6240 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2731 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,Z4771,Z970,Z970⟩,⟨(R u36 Z1834 36),(R (R Z6388 u24 24) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2782 102),(R Z7236 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z261,Z3998,Z261,Z261⟩,⟨Z1142,(R Z5146 u124 124),Z1142,Z1142⟩,⟨(R u106 Z2112 106),(R (R Z6794 u24 24) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3018,(R (R Z7402 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4266,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1393,(R Z5362 u126 126),Z1393,Z1393⟩,⟨Z2351,(R (R Z6949 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3261 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4508 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5860 u124 124),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2568 113),(R Z7116 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3517,Z7724,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,Z4809,Z1006,Z1006⟩,⟨(R u102 Z1901 102),(R Z6576 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2840 127),(R Z7267 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4042 u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1242 26),Z5195,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u106 Z2176 106),Z6817,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3091,Z7451,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z608 76),(R Z4310 u126 126),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5412,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4546 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1630 u24 24),Z5996,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7781 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1058,(R Z4881 u124 124),Z1058,Z1058⟩,⟨(R (R u102 Z1972 102) u104 104),Z6716,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2886,Z7296,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z340 79),Z4166,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1296 26),(R Z5256 u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2224,Z6853,Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4368 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z5659,Z1494,Z1494⟩,⟨(R Z2504 u104 104),(R (R Z7048 u74 74) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3380,Z7631,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z787 79),Z4680,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6148 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7195 u82 82) u104 104),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3907,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1093,(R Z5071 u124 124),Z1093,Z1093⟩,⟨Z2029,(R Z6747 u74 74),Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z7339,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4210,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1343,(R Z5308 u124 124),Z1343,Z1343⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6910 u82 82) u104 104),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u63 Z3237 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,(R Z4464 u124 124),Z690,Z690⟩,⟨(R u26 Z1511 26),(R Z5745 u124 124),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2535 113),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3464,Z7686,Z3464,Z3464⟩⟩,⟨⟨(R u26 Z875 26),(R Z4720 u126 126),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1817,Z6298,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R Z7216 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29822 ok29822)
