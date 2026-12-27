import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s24845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080966176089964602) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 1135030265761988694) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 747678907909849108) (lf 48933972369429) (lf 48933972369429)) (lf 16980599027)) (node (node (lf 5033271307) (lf 9150512881256066826256) (lf 5033271307) (lf 5033271307)) (node (lf 66524279136309) (lf 14966734898) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305037) (lf 108863999754296) (lf 15101305037) (lf 15101305037)) (lf 17249050849)) (node (node (lf 1243039678052057092) (lf 15032909868) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1630403) (lf 990899676537126980) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 990885383758381098) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162439)) (node (node (lf 1826971) (lf 123157785247802) (lf 1826971) (lf 1826971)) (node (lf 51132458688525) (lf 7231952413996934955016) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315699) (lf 1098986069003272260) (lf 16846315699) (lf 16846315699)) (lf 3424633))) (node (node (node (lf 1204359) (lf 981896882039767116) (lf 1204359) (lf 1204359)) (node (lf 33538930286643) (lf 990866691188293640) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135043605) (lf 945837291514511380) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792889672658288700)) (node (node (lf 9887797121270128132100) (lf 819754091852234792) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 94905178124558541550600218) (lf 1826896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 12617351228) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 14429642899) (lf 1008923975952810030) (lf 14429642899) (lf 14429642899)) (node (lf 12027664488512300269574) (lf 990902975072010314) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 101162318168120) (lf 16040943787) (lf 16040943787)) (lf 3162451)) (node (node (lf 88859811084653856798556166) (lf 8043708269816829296716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027460) (lf 9395896332) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104664576181) (lf 945866979670638666) (lf 139104664576181) (lf 139104664576181)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 136352529055828) (lf 10000375941) (lf 10000375941)) (node (lf 103915996995733) (lf 1044912086343999500) (lf 103915996995733) (lf 103915996995733)) (node (lf 1549304248486510676) (lf 108862791794726) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 1056891)) (node (node (lf 11745222795) (lf 1117004865827602472) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026805) (lf 16376389748) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925315) (lf 134153707094086) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 1269899) (lf 9298077846437966217268) (lf 1269899) (lf 1269899)) (node (lf 127556637982856) (lf 122609640243282) (lf 127556637982856) (lf 127556637982856)) (node (lf 1957999) (lf 103361341423676) (lf 1957999) (lf 1957999)) (lf 3244381)) (node (node (lf 90068884478223274941366282) (lf 1135030265090900044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998051014) (lf 882782500026875916) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130775) (lf 1044956066809086032) (lf 16712130775) (lf 16712130775)) (lf 13086752812))) (node (node (node (lf 13356032135) (lf 138553499082876) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 1004418175557320724) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 11409227818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056383)) (node (node (lf 1204243) (lf 918833285130780716) (lf 1204243) (lf 1204243)) (node (lf 516155) (lf 1004410481391730744) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 134154512400466) (lf 7047274567) (lf 7047274567)) (lf 3440955)) (node (node (lf 14832607381) (lf 918834384642506806) (lf 14832607381) (lf 14832607381)) (node (lf 120410416439435) (lf 630578719991365640) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 7748542345840383574084) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244397)) (node (node (lf 11142328850567594819598) (lf 9150666037728258162766) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026216531) (lf 9002956940865608237068) (lf 63228026216531) (lf 63228026216531)) (lf 136905775554745) (lf 123157383241780)))) (node (node (node (node (lf 548869) (lf 113262784528448) (lf 548869) (lf 548869)) (node (lf 92487031319406406267060242) (lf 1117024664016584816) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327135158341) (lf 7453367392674450538516) (lf 64327135158341) (lf 64327135158341)) (lf 16846315739)) (node (node (lf 11476770955) (lf 8855419019271705673744) (lf 11476770955) (lf 11476770955)) (node (lf 35737953542185) (lf 12617244732) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 12348751928) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 1243039680132456452) (lf 963882476215304236) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 11953940565911115702338) (lf 1099000917779185732) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16175145191) (lf 846777890921480248) (lf 16175145191) (lf 16175145191)) (lf 3342663)) (node (node (lf 1564815) (lf 1135030263882940474) (lf 1564815) (lf 1564815)) (node (lf 44535388872717) (lf 7453151215494289850380) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867123) (lf 1098986069003436100) (lf 68727597867123) (lf 68727597867123)) (lf 3219847))) (node (node (node (lf 1597579) (lf 1135019269370642508) (lf 1597579) (lf 1597579)) (node (lf 64325524299827) (lf 9396019212) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 9002956945263654748180) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245789)) (node (node (lf 9731940485) (lf 1135006070465789992) (lf 9731940485) (lf 9731940485)) (node (lf 103916399583387) (lf 778328) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 13153992772) (lf 942187) (lf 942187)) (lf 3440913)) (node (node (lf 10134659209) (lf 819754093865517108) (lf 10134659209) (lf 10134659209)) (node (lf 15503843527) (lf 122609103372362) (lf 15503843527) (lf 15503843527)) (node (lf 1126030764498567338) (lf 9003002001051137835064) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342675)) (node (node (lf 819750800901554310) (lf 981896874993287244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 9396125708) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104664461493) (lf 990902975944425546) (lf 139104664461493) (lf 139104664461493)) (lf 123158389719056))) (node (node (node (lf 1105927) (lf 123159665205334) (lf 1105927) (lf 1105927)) (node (lf 134702859493557) (lf 12819005460) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133398278219) (lf 11140792358) (lf 51133398278219) (lf 51133398278219)) (lf 1007711)) (node (node (lf 13892968591) (lf 136347495596072) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860085) (lf 1099000915765919782) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 127556905664586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023)) (node (node (lf 14698111123) (lf 1116991671688134708) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 122610311200856) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 9002956967253887303740) (lf 16175194347) (lf 16175194347)) (lf 3162467)) (node (node (lf 837765199679471754) (lf 123159127425102) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 909804095912099852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781975) (lf 1099005860212703312) (lf 16577781975) (lf 16577781975)) (lf 10939433004))) (node (node (node (lf 1188959098322862084) (lf 79167790317584) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 135802102669479) (lf 1004423673115541524) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 134151828045866) (lf 68725718605909) (lf 68725718605909)) (lf 1958079)) (node (node (lf 10134659219) (lf 1135006070465789996) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 1004418178241675324) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 16375513176) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 120958896783508) (lf 1116992771199598646) (lf 120958896783508) (lf 120958896783508)) (node (lf 8634004080183119200394) (lf 97865662087176) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140753663541480) (lf 9002920942854914785348) (lf 140753663541480) (lf 140753663541480)) (lf 3285391)) (node (node (lf 11745419407) (lf 1117010363385823316) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020455122562727954) (lf 93468420816916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136905641238713) (lf 107214598209590)))) (node (node (node (node (lf 286739) (lf 15033720896) (lf 286739) (lf 286739)) (node (lf 133603213615283) (lf 12818677855) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672078421) (lf 8117450179329202356244) (lf 64327672078421) (lf 64327672078421)) (lf 16846119099)) (node (node (lf 11476885643) (lf 9150666003643397701648) (lf 11476885643) (lf 11476885643)) (node (lf 12416639157) (lf 14966882372) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 107764756545596) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 1482901) (lf 123159127375916) (lf 1482901) (lf 1482901)) (node (lf 97926681115943859833552900) (lf 122608834773062) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016101) (lf 7453367412465659838520) (lf 16712016101) (lf 16712016101)) (lf 3293515)) (node (node (lf 319523) (lf 15033073728) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 91268860657676) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867061) (lf 990900776921169990) (lf 68727597867061) (lf 68727597867061)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 123159128334414) (lf 1409359877) (lf 1409359877)) (node (lf 64325255864341) (lf 1004411577950584844) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 8560280123490093989908) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224719037)) (node (node (lf 1171471) (lf 123157516566568) (lf 1171471) (lf 1171471)) (node (lf 138001260109979) (lf 14967079004) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 127556503011396) (lf 1990885) (lf 1990885)) (lf 3195157)) (node (node (lf 101165137297544) (lf 9297996781644673400884) (lf 101165137297544) (lf 101165137297544)) (node (lf 127008023109831) (lf 122610311200848) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722466349) (lf 882808888305942588) (lf 62129722466349) (lf 62129722466349)) (lf 3178841)) (node (node (lf 8486322024707295297670) (lf 1135019264605585484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806795) (lf 7453313345080875483148) (lf 61028331806795) (lf 61028331806795)) (node (lf 1117027414004498612) (lf 1098989367538319434) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 112161125400616))) (node (node (node (lf 9597689991) (lf 123159933640794) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675520925874) (lf 882786897200971796) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 121510733439179) (lf 97867943788586) (lf 121510733439179) (lf 121510733439179)) (lf 2105595)) (node (node (lf 10035172900632860393480) (lf 131956428636200) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311917) (lf 1099000916034355242) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 720976) (lf 7047258181) (lf 7047258181)) (lf 3326259)) (node (node (lf 10403094669) (lf 1008926175378751540) (lf 10403094669) (lf 10403094669)) (node (lf 99740291179273090748661770) (lf 134155384815704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 990895279363031100) (lf 16040943823) (lf 16040943823)) (lf 3342691)) (node (node (lf 8633913991695749628042) (lf 8855401038958056620110) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418129) (lf 909804097791148044) (lf 62127843418129) (lf 62127843418129)) (node (lf 2039929) (lf 8560280157574954451026) (lf 2039929) (lf 2039929)) (lf 15033720876))) (node (node (node (lf 1188972292932182020) (lf 9150395787665754980368) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 7010591510958326464662) (lf 1099000914557960212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567303803656110156) (lf 11946033202) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 8658067577)) (node (node (lf 12013723795) (lf 123157516566572) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288241696) (lf 1004411581708681284) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 134155988795496) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 270351) (lf 1008923976489680950) (lf 270351) (lf 270351)) (node (lf 44535388921925) (lf 108860778528776) (lf 44535388921925) (lf 44535388921925)) (node (lf 7718199347) (lf 1098986069003206724) (lf 7718199347) (lf 7718199347)) (lf 3482023)) (node (node (lf 8781505959233624260750) (lf 136354475212884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113218) (lf 107762072190996) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1153058410315284664) (lf 1135014320695902262)))) (node (node (node (node (lf 1204357) (lf 138551552344128) (lf 1204357) (lf 1204357)) (node (lf 8929043885775664726162) (lf 14966390792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 9002902902068126203924) (lf 64327403610133) (lf 64327403610133)) (lf 68727329366077)) (node (node (lf 1155085) (lf 4295327784) (lf 1155085) (lf 1155085)) (node (lf 136351858475188) (lf 13556768842) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101313244) (lf 115461338054716) (lf 15101313244) (lf 15101313244)) (lf 3211529)) (node (node (lf 1237127) (lf 123159932780588) (lf 1237127) (lf 1237127)) (node (lf 1630279) (lf 122609103142986) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 8560199078488010473528) (lf 7315742795) (lf 7315742795)) (lf 3211601)) (node (node (lf 1400995) (lf 123159664312384) (lf 1400995) (lf 1400995)) (node (lf 121509793849541) (lf 103363488743436) (lf 121509793849541) (lf 121509793849541)) (node (lf 112434528969722038816768052) (lf 1044946171204337738) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 119859854393428) (lf 4630683653) (lf 4630683653)) (node (lf 11363716799950966136852) (lf 1004418175020449804) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9076798001593970114710) (lf 97867675353126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606975676)) (node (node (lf 9731956875) (lf 5637668904) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029082) (lf 884831) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 13288210502) (lf 1990887) (lf 1990887)) (lf 3326229)) (node (node (lf 12349243528) (lf 1116991671687970868) (lf 12349243528) (lf 12349243528)) (node (lf 15637995657) (lf 122609640079442) (lf 15637995657) (lf 15637995657)) (node (lf 110016382146554406048989228) (lf 909830486070214716) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359067)) (node (node (lf 57728185999369) (lf 1008926176989364300) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 7453367388276404027404) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 120952453791824) (lf 8121147447) (lf 8121147447)) (lf 138549404860456))) (node (node (node (lf 11208351879) (lf 131956429316208) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675520925844) (lf 909808494965243924) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 138003407855819) (lf 108863060230186) (lf 138003407855819) (lf 138003407855819)) (lf 2105535)) (node (node (lf 10035389081661512712200) (lf 123156979630124) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16980091067) (lf 1004418177570586674) (lf 16980091067) (lf 16980091067)) (node (lf 16443580645) (lf 16375513168) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 14832328845) (lf 9150666023434607001652) (lf 14832328845) (lf 14832328845)) (node (lf 113813212455051) (lf 1099000919389798492) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 7453376426261984362564) (lf 16040714415) (lf 16040714415)) (lf 3309929)) (node (node (lf 59927477723149) (lf 9298140911126400680014) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271052884082704) (lf 990868890010124300) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 66527500640313) (lf 1098999263142838360) (lf 66527500640313) (lf 66527500640313)) (lf 123156980588590))) (node (node (node (lf 1122437) (lf 927820693713305616) (lf 1122437) (lf 1122437)) (node (lf 9076653868811560468630) (lf 11409285162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 11946262578) (lf 139103053766861) (lf 139103053766861)) (lf 8658034753)) (node (node (lf 14161436819) (lf 123157785034796) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 945863680263340100) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 91265371340838) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 778255) (lf 981886979388473402) (lf 778255) (lf 778255)) (node (lf 51132458688581) (lf 9127526408) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662515) (lf 945863681135755332) (lf 16443662515) (lf 16443662515)) (lf 3277173)) (node (node (lf 16107552912) (lf 9150566962934502342742) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 120956211920916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056315) (lf 918841538850160698))))) (node (node (node (node (node (lf 90117) (lf 1135009371618508858) (lf 90117) (lf 90117)) (node (lf 32439284441139) (lf 1080987070501879898) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995625029) (lf 7231970434992514236436) (lf 51132995625029) (lf 51132995625029)) (lf 16980599019)) (node (node (lf 5033517067) (lf 123154966675472) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558569) (lf 12819300408) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980386013) (lf 111063023042616) (lf 16980386013) (lf 16980386013)) (lf 17249018097)) (node (node (lf 1243039680132456466) (lf 136347495432236) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1663171) (lf 1044942872669577284) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044840) (lf 9003056036550084984874) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3211591)) (node (node (lf 1237135) (lf 1135009369000935482) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 9002956938666584981512) (lf 59928551710733) (lf 59928551710733)) (node (lf 16309182643) (lf 8560280149878373056580) (lf 16309182643) (lf 16309182643)) (lf 3449251))) (node (node (node (lf 1335431) (lf 123158993854540) (lf 1335431) (lf 1335431)) (node (lf 31339638579221) (lf 1044909887320743944) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 8117513229723985657876) (lf 1761367) (lf 1761367)) (lf 114852675792889672121417788)) (node (node (lf 9731940491) (lf 98960341893160) (lf 9731940491) (lf 9731940491)) (node (lf 103916399648939) (lf 14094426194) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 134153036005436) (lf 876645) (lf 876645)) (lf 3178765)) (node (node (lf 12282159239) (lf 1008926174976098350) (lf 12282159239) (lf 12282159239)) (node (lf 12027736546106338197510) (lf 1004423676739420234) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 1098979471933440056) (lf 16846250187) (lf 16846250187)) (lf 3195219)) (node (node (lf 88859811120682653817520134) (lf 1008919579919499340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990904631520952460) (lf 115458116829196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104933028069) (lf 9002956974950468698186) (lf 139104933028069) (lf 139104933028069)) (lf 107212047908880))) (node (node (node (lf 13221601413) (lf 138551552344148) (lf 13221601413) (lf 13221601413)) (node (lf 134702859460787) (lf 76973062479884) (lf 134702859460787) (lf 134702859460787)) (node (lf 189124053770326) (lf 111061815083046) (lf 189124053770326) (lf 189124053770326)) (lf 1056863)) (node (node (lf 13892706443) (lf 123159127375912) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026797) (lf 882796792805621798) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925283) (lf 13556645962) (lf 1925283) (lf 1925283)) (lf 3309867)) (node (node (lf 1532059) (lf 1008919578308886580) (lf 1532059) (lf 1532059)) (node (lf 127556637982856) (lf 1098993770618060882) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584211023) (lf 1098981670956695612) (lf 7584211023) (lf 7584211023)) (lf 3277149)) (node (node (lf 102816082649227) (lf 9150666036628746534988) (lf 102816082649227) (lf 102816082649227)) (node (lf 999912930287337614) (lf 9002893890470824935436) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130743) (lf 120953527566416) (lf 16712130743) (lf 16712130743)) (lf 112161125400620))) (node (node (node (lf 7305658333200028598407) (lf 1117024662070427760) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957911) (lf 81370236518420) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 120957688315946) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023663)) (node (node (lf 3422724115) (lf 98961684070444) (lf 3422724115) (lf 3422724115)) (node (lf 516151) (lf 1004418177973239864) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 14764703832) (lf 7047274535) (lf 7047274535)) (lf 3522875)) (node (node (lf 14832607373) (lf 100061195796534) (lf 14832607373) (lf 14832607373)) (node (lf 129207314768011) (lf 81372987424776) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242064) (lf 909834882774548548) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3260781)) (node (node (lf 11745452199) (lf 981902372551442516) (lf 11745452199) (lf 11745452199)) (node (lf 63228026183699) (lf 76973062422540) (lf 63228026183699) (lf 63228026183699)) (lf 136905775456441) (lf 123158390014004)))) (node (node (node (node (lf 90119) (lf 13086916672) (lf 90119) (lf 90119)) (node (lf 100617462112403) (lf 1135039062526099568) (lf 100617462112403) (lf 100617462112403)) (node (lf 46734814781461) (lf 882786896194338836) (lf 46734814781461) (lf 46734814781461)) (lf 16846315707)) (node (node (lf 13624254603) (lf 1080987065535823888) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023605) (lf 14966816828) (lf 66524816023605) (lf 66524816023605)) (node (lf 778331) (lf 127555697705016) (lf 778331) (lf 778331)) (lf 3187075)) (node (node (lf 1220755) (lf 123158993141804) (lf 1220755) (lf 1220755)) (node (lf 11953868503918561476612) (lf 122608834707526) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712016103) (lf 8117414170323392626744) (lf 16712016103) (lf 16712016103)) (lf 3162443)) (node (node (lf 1826959) (lf 123158993141824) (lf 1826959) (lf 1826959)) (node (lf 59929625501773) (lf 7748299120674179547148) (lf 59929625501773) (lf 59929625501773)) (node (lf 66528306159701) (lf 909835983628353606) (lf 66528306159701) (lf 66528306159701)) (lf 3375485))) (node (node (node (lf 1335443) (lf 113262784577614) (lf 1335443) (lf 1335443)) (node (lf 64324987412501) (lf 14966423564) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 990873288056700948) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245757)) (node (node (lf 13758505101) (lf 100059853537320) (lf 13758505101) (lf 13758505101)) (node (lf 138001394393259) (lf 1826904) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 115461874925636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297)) (node (node (lf 12416376981) (lf 1008906384169156660) (lf 12416376981) (lf 12416376981)) (node (lf 13893165191) (lf 1099000918181838922) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930667) (lf 7453367414664683094076) (lf 68727060930667) (lf 68727060930667)) (lf 3408215)) (node (node (lf 1035927981531652258) (lf 123158993207372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960037978252) (lf 134149814779916) (lf 120960037978252) (lf 120960037978252)) (node (lf 1135043461982863588) (lf 9003002010946742485066) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 10939105320))) (node (node (node (lf 2617319431) (lf 1080981571400237142) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025301) (lf 9932890132) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357961290) (lf 127554489745446) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 974943)) (node (node (lf 7600842263877932630150) (lf 981902372551442472) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860077) (lf 1004410480452206634) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 13556875338) (lf 1876069) (lf 1876069)) (lf 3408175)) (node (node (lf 12550627467) (lf 1008923976355463220) (lf 12550627467) (lf 12550627467)) (node (lf 50033081294923) (lf 127550328922200) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 1044938474623008828) (lf 16175194343) (lf 16175194343)) (lf 3195235)) (node (node (lf 1053944579064422562) (lf 1080977167783460942) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434573) (lf 7748542315054057996300) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781943) (lf 134148204101712) (lf 16577781943) (lf 16577781943)) (lf 13086916652))) (node (node (node (lf 9740061023700435124228) (lf 123154966315024) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617327796375) (lf 1044916484390510612) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 101167015591986) (lf 68725718605901) (lf 68725718605901)) (lf 1827007)) (node (node (lf 10403094675) (lf 837769590141796396) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 103361341546556) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 14764834908) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 120958896783500) (lf 9150503894947532996662) (lf 120958896783500) (lf 120958896783500)) (node (lf 8634058123378647646346) (lf 101164197019656) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990771) (lf 107758045757508) (lf 1990771) (lf 1990771)) (lf 3375473)) (node (node (lf 16040452263) (lf 123159932780628) (lf 16040452263) (lf 16040452263)) (node (lf 133605361377491) (lf 97866467393556) (lf 133605361377491) (lf 133605361377491)) (lf 141303956185273) (lf 123157517459510)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033983040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816619585683) (lf 666607518017028104) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076821) (lf 8560172037099036901396) (lf 51133264076821) (lf 51133264076821)) (lf 9298289549712696230074)) (node (node (lf 13624369291) (lf 98959536521256) (lf 13624369291) (lf 13624369291)) (node (lf 136901614297269) (lf 13288333382) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827035) (lf 108864268189756) (lf 1827035) (lf 1827035)) (lf 3318163)) (node (node (lf 12147925125) (lf 15033073708) (lf 12147925125) (lf 12147925125)) (node (lf 15369609413) (lf 990900776048754758) (lf 15369609413) (lf 15369609413)) (node (lf 16712081641) (lf 882806687403638840) (lf 16712081641) (lf 16712081641)) (lf 3342667)) (node (node (lf 352291) (lf 136347495596096) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 93467883945996) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528305913909) (lf 9003002008747719229510) (lf 66528305913909) (lf 66528305913909)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 1080977167783411747) (lf 4630585349) (lf 4630585349)) (node (lf 64325524299797) (lf 1004413776973873164) (lf 64325524299797) (lf 64325524299797)) (node (lf 999917328870719638) (lf 9003001981259928535060) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224522429)) (node (node (lf 3154255887) (lf 1116992771199516712) (lf 3154255887) (lf 3154255887)) (node (lf 138001260044443) (lf 15570108511) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 13154222148) (lf 1876163) (lf 1876163)) (lf 3227925)) (node (node (lf 10067542152) (lf 918833285130879028) (lf 10067542152) (lf 10067542152)) (node (lf 8486466157489704943750) (lf 14966161488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792233005) (lf 9002893916859104002108) (lf 68726792233005) (lf 68726792233005)) (lf 3211609)) (node (node (lf 31338833174537) (lf 1008923977966075980) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028331806791) (lf 828739302619283468) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135041812513980596) (lf 115454627168336) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 15033720872))) (node (node (node (lf 10134560903) (lf 1117012567442522202) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759956) (lf 1004410478975811604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733439131) (lf 101166478721066) (lf 121510733439131) (lf 121510733439131)) (lf 2105591)) (node (node (lf 10035389073414974177288) (lf 136354475212840) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 68723570810925) (lf 846774592856358962) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852630117) (lf 14764703824) (lf 7852630117) (lf 7852630117)) (lf 3375413)) (node (node (lf 12684845205) (lf 9150566944242804670516) (lf 12684845205) (lf 12684845205)) (node (lf 99740291233316286277107722) (lf 1044956066809110620) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 9003002003250161090620) (lf 16040943791) (lf 16040943791)) (lf 3178857)) (node (node (lf 33538124898317) (lf 1008926177123582030) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513271052884099148) (lf 9002920912068589207564) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 66528306077785) (lf 990907373990936658) (lf 66528306077785) (lf 66528306077785)) (lf 15033983020))) (node (node (node (lf 9731907719) (lf 123154966511632) (lf 9731907719) (lf 9731907719)) (node (lf 9076653869361651925158) (lf 12819152934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287716428) (lf 11946098738) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 8658067569)) (node (node (lf 14161207443) (lf 1116992771199516716) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705601568) (lf 909834883244310596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 16375513196) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 778273) (lf 1008926175512969270) (lf 778273) (lf 778273)) (node (lf 51132727140427) (lf 111059801817096) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577896691) (lf 945863679793578052) (lf 16577896691) (lf 16577896691)) (lf 3539313)) (node (node (lf 16174669969) (lf 138553498501204) (lf 16174669969) (lf 16174669969)) (node (lf 981902380672499858) (lf 9932767252) (lf 981902380672499858) (lf 981902380672499858)) (lf 1121531563521933496) (lf 102265520652346)))) (node (node (node (node (lf 1335429) (lf 927853686511222860) (lf 1335429) (lf 1335429)) (node (lf 8929061900174174208146) (lf 945830694914506760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045637) (lf 909808495837659156) (lf 64327672045637) (lf 64327672045637)) (lf 68727329235005)) (node (node (lf 42334217707533) (lf 113254932512808) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 14966931530) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 12617187388) (lf 140752589668572) (lf 140752589668572)) (lf 3227913)) (node (node (lf 1499287) (lf 131956428636204) (lf 1499287) (lf 1499287)) (node (lf 56630687948871) (lf 1004418179181199434) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742763) (lf 909828287046959160) (lf 7315742763) (lf 7315742763)) (lf 3244369)) (node (node (lf 1466531) (lf 123159932780608) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 107761535320076) (lf 112713566560397) (lf 112713566560397)) (node (lf 112434676543674628493180980) (lf 111057922818122) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 15033720916) (lf 9463472261) (lf 9463472261)) (node (lf 103916265447603) (lf 76972190007308) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882133) (lf 101166210285606) (lf 66526426882133) (lf 66526426882133)) (lf 1153060609606779068)) (node (node (lf 9731956871) (lf 15032909864) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150619963546) (lf 1826924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 13288276038) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 1269787) (lf 1135006070465888308) (lf 1269787) (lf 1269787)) (node (lf 15637979273) (lf 1004423677276291154) (lf 15637979273) (lf 15637979273)) (node (lf 110016824881924623630434348) (lf 9002920938456868274236) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3391835)) (node (node (lf 1333122668064743432) (lf 8855419052257054507084) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 113813078204559) (lf 882782498147827724) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 127550328864848) (lf 7986667575) (lf 7986667575)) (lf 100066497314860))) (node (node (node (lf 13355835527) (lf 136354475565176) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 1004413777510744084) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 111062083518506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056439)) (node (node (lf 9731956877) (lf 819754091852234796) (lf 9731956877) (lf 9731956877)) (node (lf 16980091061) (lf 1044932977064927282) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 14093582418) (lf 15638241477) (lf 15638241477)) (lf 3506487)) (node (node (lf 14832607387) (lf 9298276004821570879540) (lf 14832607387) (lf 14832607387)) (node (lf 129207314784459) (lf 127550597431391) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 891820485607211076) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342697)) (node (node (lf 1351139265865949196) (lf 1080987069696573518) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1728595) (lf 76973062357004) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943288) (lf 134148204101720) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 123158389964846))) (node (node (node (lf 1187977) (lf 7896134284241535614992) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 14966669354) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 134152364916786) (lf 14832853197) (lf 14832853197)) (lf 8657969217)) (node (node (lf 7748434236364146507923) (lf 1135009369000722476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 1004418178778546244) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 990883184735125542) (lf 66528037642281) (lf 66528037642281)) (lf 3260741)) (node (node (lf 1269911) (lf 123157785083962) (lf 1269911) (lf 1269911)) (node (lf 59928551710789) (lf 127552476479496) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 9002956971651933814852) (lf 16577880275) (lf 16577880275)) (lf 3309941)) (node (node (lf 16107552912) (lf 9298140915524447191126) (lf 16107552912) (lf 16107552912)) (node (lf 51133264076883) (lf 9932996628) (lf 51133264076883) (lf 51133264076883)) (lf 8389615707) (lf 107214866645050))))) (node (node (node (node (node (lf 155653) (lf 1135014320964337722) (lf 155653) (lf 155653)) (node (lf 92487031301390908245950482) (lf 1117015867520909402) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045651) (lf 846758099712180244) (lf 64327672045651) (lf 64327672045651)) (lf 16980599003)) (node (node (lf 9597722763) (lf 1008923973939544080) (lf 9597722763) (lf 9597722763)) (node (lf 66524816023607) (lf 14966784056) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353229) (lf 12348686392) (lf 16980353229) (lf 16980353229)) (lf 17249018081)) (node (node (lf 10182981059645083369476) (lf 138546787123244) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1728707) (lf 107759388057668) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860028456) (lf 6936804531906789441586) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3227975)) (node (node (lf 1564823) (lf 8043744288718243676218) (lf 1564823) (lf 1564823)) (node (lf 51132727140421) (lf 81373255860236) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224480056519836713138) (lf 990899677409542212) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321))) (node (node (node (lf 1204363) (lf 123158994116684) (lf 1204363) (lf 1204363)) (node (lf 64325255864371) (lf 666609717040283660) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 8560235087493820203028) (lf 48934106587207) (lf 48934106587207)) (lf 114852565098911132447113276)) (node (node (lf 112709673787531) (lf 918833285130780712) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916399648923) (lf 14093639762) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 108864805060676) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 14429642887) (lf 6863008549512073887796) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504384708614) (lf 1044946171204460618) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 9002956965054864048184) (lf 16846250155) (lf 16846250155)) (lf 3277139)) (node (node (lf 100617059360903) (lf 8855365009061525962828) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713499443340) (lf 9395961868) (lf 112713499443340) (lf 112713499443340)) (node (lf 139104933028021) (lf 111057922883658) (lf 139104933028021) (lf 139104933028021)) (lf 107212048072720))) (node (node (node (lf 13221666949) (lf 981902379597906006) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573461) (lf 122604942622732) (lf 134702322573461) (lf 134702322573461)) (node (lf 189124053770324) (lf 11140726822) (lf 189124053770324) (lf 189124053770324)) (lf 1007735)) (node (node (lf 11745222791) (lf 1117005965339246632) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311931) (lf 91265841168422) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 115462277578826) (lf 1990851) (lf 1990851)) (lf 3326251)) (node (node (lf 1794203) (lf 9150512901047276126260) (lf 1794203) (lf 1794203)) (node (lf 15570878600) (lf 1099000918718709842) (lf 15570878600) (lf 15570878600)) (node (lf 7584210991) (lf 945859281747066940) (lf 7584210991) (lf 7584210991)) (lf 3318163)) (node (node (lf 129205167055019) (lf 9298276018015710412876) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998050958) (lf 7453376395475658784780) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880279) (lf 1098999263142838352) (lf 16577880279) (lf 16577880279)) (lf 113260637044780))) (node (node (node (lf 1122313) (lf 1135039060579942512) (lf 1122313) (lf 1122313)) (node (lf 135802102669491) (lf 122605479329812) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 127554758180906) (lf 1810525) (lf 1810525)) (lf 2023647)) (node (node (lf 5570207763) (lf 123157382332460) (lf 5570207763) (lf 5570207763)) (node (lf 516143) (lf 1004413780195098684) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 15570108504) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 103364428988556) (lf 963870381587300406) (lf 103364428988556) (lf 103364428988556)) (node (lf 8634058124478226456770) (lf 91268592222216) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194345) (lf 8117477227315245695044) (lf 16175194345) (lf 16175194345)) (lf 3309933)) (node (node (lf 11745452175) (lf 123159664312404) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222141603906) (lf 990868891083964428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 141303956283625) (lf 1135014320561684532)))) (node (node (node (node (lf 155655) (lf 117660831105088) (lf 155655) (lf 155655)) (node (lf 133602945179827) (lf 105015306608690) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158293) (lf 7748515297854340235284) (lf 64327135158293) (lf 64327135158293)) (lf 16846250203)) (node (node (lf 11476787339) (lf 1117015862554853392) (lf 11476787339) (lf 11476787339)) (node (lf 66524279119913) (lf 13154902084) (lf 66524279119913) (lf 66524279119913)) (node (lf 778327) (lf 12348915768) (lf 778327) (lf 778327)) (lf 3219847)) (node (node (lf 12147925139) (lf 1080976068271767596) (lf 12147925139) (lf 12147925139)) (node (lf 11953940561512599404548) (lf 1004418178912763974) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803301) (lf 8560136028093227171896) (lf 136905372803301) (lf 136905372803301)) (lf 3195211)) (node (node (lf 999903581216882830) (lf 1117004865827602496) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 51132727140365) (lf 666609717912698892) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727597867109) (lf 108857557385286) (lf 68727597867109) (lf 68727597867109)) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 963883583041880142) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538930286613) (lf 882782499154460684) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116164759) (lf 81371108933652) (lf 135804116164759) (lf 135804116164759)) (lf 139105067049149)) (node (node (lf 13758472325) (lf 918834384642424872) (lf 13758472325) (lf 13758472325)) (node (lf 102816351084699) (lf 14765514844) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 13154058308) (lf 1892581) (lf 1892581)) (lf 3490065)) (node (node (lf 12416376969) (lf 837768491032854580) (lf 12416376969) (lf 12416376969)) (node (lf 15503909063) (lf 122609640030288) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930637) (lf 882808886963765308) (lf 68727060930637) (lf 68727060930637)) (lf 3424599)) (node (node (lf 1035923583015338118) (lf 1080976068271833164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 7231925394598193938444) (lf 1695823) (lf 1695823)) (node (lf 9298276040563618513076) (lf 1044946171472969802) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 100066497314856))) (node (node (node (lf 4764803079) (lf 1135024766928781398) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460757) (lf 14966489108) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608357357961242) (lf 11140956198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 909407)) (node (node (lf 1187857) (lf 123159664312360) (lf 1187857) (lf 1187857)) (node (lf 35738221977645) (lf 1004418177033715754) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726437) (lf 134153975529546) (lf 7315726437) (lf 7315726437)) (lf 3162419)) (node (node (lf 14698111115) (lf 8855401024664405458996) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385855918146) (lf 7248535640) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194319) (lf 103361341489212) (lf 16175194319) (lf 16175194319)) (lf 3260771)) (node (node (lf 1053937981793255562) (lf 8043744299713359953998) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523155985) (lf 909804096448970764) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577650871) (lf 115455969394770) (lf 16577650871) (lf 16577650871)) (lf 117658683621420))) (node (node (node (lf 1188972292462395396) (lf 918813493921415184) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 135801968418983) (lf 81371108990996) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556749) (lf 103366038880306) (lf 68725718556749) (lf 68725718556749)) (lf 9445859000902036996286)) (node (node (lf 12013707411) (lf 100059853537324) (lf 12013707411) (lf 12013707411)) (node (lf 11806208975238779568160) (lf 122608163848252) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 134155183489116) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 120958896734348) (lf 1116992771199762486) (lf 120958896734348) (lf 120958896734348)) (node (lf 8634058124478159274122) (lf 103363220307976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 990899676335702084) (lf 7852679251) (lf 7852679251)) (lf 3408241)) (node (node (lf 16040452239) (lf 1117012562409111636) (lf 16040452239) (lf 16040452239)) (node (lf 120410953375891) (lf 101165002326036) (lf 120410953375891) (lf 120410953375891)) (lf 1153058410315284712) (lf 123158390030390)))) (node (node (node (node (lf 1106053) (lf 131954482479168) (lf 1106053) (lf 1106053)) (node (lf 6863008549520194945170) (lf 1004384089891045384) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610181) (lf 882786898073387028) (lf 64327403610181) (lf 64327403610181)) (lf 2072701)) (node (node (lf 13624500363) (lf 100059182366760) (lf 13624500363) (lf 13624500363)) (node (lf 16711622839) (lf 14966898758) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 111063291478076) (lf 1827031) (lf 1827031)) (lf 3326211)) (node (node (lf 5838921751) (lf 981902372551442476) (lf 5838921751) (lf 5838921751)) (node (lf 13758931077) (lf 1044943972181205062) (lf 13758931077) (lf 13758931077)) (node (lf 1117024664621465828) (lf 882806689282687032) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490127)) (node (node (lf 417827) (lf 138546787287104) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 97865930522636) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329169461) (lf 9003056051943247773766) (lf 68727329169461) (lf 68727329169461)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 1135020368882270286) (lf 1409392645) (lf 1409392645)) (node (lf 11363716799950966136882) (lf 122604942393356) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951382) (lf 1044916484659019796) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104664395965)) (node (node (lf 5301739535) (lf 123157785034792) (lf 5301739535) (lf 5301739535)) (node (lf 7010609527555859234970) (lf 15571083368) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 134153572876356) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 12349259924) (lf 98961684168756) (lf 12349259924) (lf 12349259924)) (node (lf 15637995717) (lf 134155384815696) (lf 15637995717) (lf 15637995717)) (node (lf 110016824881924623630630988) (lf 7748542341442337062972) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277145)) (node (node (lf 57728185999399) (lf 8855401037858544992332) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028197556295) (lf 828739304498331660) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982748852) (lf 115455969345616) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 15033983016))) (node (node (node (lf 11208302727) (lf 1135026965952036954) (lf 11208302727) (lf 11208302727)) (node (lf 1098979476296319124) (lf 891794096455729172) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139083) (lf 103365502009386) (lf 138003542139083) (lf 138003542139083)) (lf 2105583)) (node (node (lf 10035389081661512728588) (lf 138553498501160) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12685107381) (lf 1004410480989077554) (lf 12685107381) (lf 12685107381)) (node (lf 7315693637) (lf 15570108496) (lf 7315693637) (lf 7315693637)) (lf 3424565)) (node (node (lf 14832328853) (lf 1117015864970772532) (lf 14832328853) (lf 14832328853)) (node (lf 120410416455883) (lf 120953527591004) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 9003056046445689634876) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 59927477723179) (lf 8855419053356566134862) (lf 59927477723179) (lf 59927477723179)) (node (lf 1513254010252525584) (lf 945832893065330700) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 66528306077753) (lf 9003002015344788996178) (lf 66528306077753) (lf 66528306077753)) (lf 138549404860460))) (node (node (node (lf 1122439) (lf 1008918476381323280) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651925142) (lf 14966636582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287667276) (lf 120958225186866) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 8658067521)) (node (node (lf 12013756563) (lf 102258876825644) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705568800) (lf 1004413780731969604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 7453331373773036159014) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 221207) (lf 1117015865104990262) (lf 221207) (lf 221207)) (node (lf 59928820162635) (lf 9127460872) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846332147) (lf 8117513256112264724548) (lf 16846332147) (lf 16846332147)) (lf 3178869)) (node (node (lf 1425552) (lf 1008926177660452950) (lf 1425552) (lf 1425552)) (node (lf 1089988771729391762) (lf 115458653700116) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1153058410315186360) (lf 107214866481210)))) (node (node (node (node (lf 1597573) (lf 112163272949836) (lf 1597573) (lf 1597573)) (node (lf 8929061901273685835922) (lf 1004418174752014344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 81369766690836) (lf 51132995510293) (lf 51132995510293)) (lf 68726792364093)) (node (node (lf 9887652990688889487364) (lf 15032746024) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33539064487979) (lf 1564752) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589668572) (lf 120958896275516) (lf 140752589668572) (lf 140752589668572)) (lf 3260681)) (node (node (lf 1761431) (lf 136354475212844) (lf 1761431) (lf 1761431)) (node (lf 47834057990151) (lf 111057050468426) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 101160975990840) (lf 7181262891) (lf 7181262891)) (lf 3260753)) (node (node (lf 1368103) (lf 136354475212864) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 108861046964236) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104933028083) (lf 945866978328461386) (lf 139104933028083) (lf 139104933028083)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 15033983060) (lf 10000343173) (lf 10000343173)) (node (lf 101716973740181) (lf 122604942458892) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549304248486510676) (lf 103365233573926) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 1139548161054572732)) (node (node (lf 11745239183) (lf 136347495432232) (lf 11745239183) (lf 11745239183)) (node (lf 9224227823600260169882) (lf 16376127604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 127556637229126) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 6107389979) (lf 918833285667848244) (lf 6107389979) (lf 6107389979)) (node (lf 15570878660) (lf 1044950569250971730) (lf 15570878660) (lf 15570878660)) (node (lf 110016824868412175078228012) (lf 990895278289190972) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490139)) (node (node (lf 1400875) (lf 1080987069562355788) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 7748515293456293724172) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130803) (lf 7248478288) (lf 16712130803) (lf 16712130803)) (lf 102265520603180))) (node (node (node (lf 11208417415) (lf 136354475827320) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 122605479264276) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 11409162282) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056431)) (node (node (lf 9731940489) (lf 837768490630152236) (lf 9731940489) (lf 9731940489)) (node (lf 138551150198964) (lf 97863783407666) (lf 138551150198964) (lf 138551150198964)) (node (lf 16443547845) (lf 120960372670546) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 12684796045) (lf 837769590544482358) (lf 12684796045) (lf 12684796045)) (node (lf 120410282221707) (lf 134155384815724) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 9002902928456405270596) (lf 1974385) (lf 1974385)) (lf 3178861)) (node (node (lf 1433647) (lf 1117015866715603022) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 1098955282677628940) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950812216) (lf 1098999263142969436) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1135014320159031342))) (node (node (node (lf 1138699) (lf 8043708236831480463376) (lf 1138699) (lf 1138699)) (node (lf 35737953558581) (lf 12819251250) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353243) (lf 103366441533496) (lf 16980353243) (lf 16980353243)) (lf 17249050873)) (node (node (lf 1220629) (lf 112155286831148) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 107758515585092) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 9003056034351061729318) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293509)) (node (node (lf 1269903) (lf 1135009369000771642) (lf 1269903) (lf 1269903)) (node (lf 42336231399437) (lf 9127690248) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 990899676335767620) (lf 16577880243) (lf 16577880243)) (lf 3252619)) (node (node (lf 16107552912) (lf 1080987070233444438) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369477) (lf 134150351650836) (lf 48933972369477) (lf 48933972369477)) (lf 8389615675) (lf 123157785894970))))) (node (node (node (node (node (lf 286725) (lf 112163272884288) (lf 286725) (lf 286725)) (node (lf 92487031319405306755432466) (lf 1135030266030424154) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995624981) (lf 9002857866071852417044) (lf 51132995624981) (lf 51132995624981)) (lf 16980598971)) (node (node (lf 10403029131) (lf 1008926172962832400) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136297) (lf 12819333180) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232520908) (lf 115461069619256) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17248952545)) (node (node (lf 10182981059645083369476) (lf 112155823800364) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 122608700719172) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 882803390747803698) (lf 136905372803303) (lf 136905372803303)) (lf 3260743)) (node (node (lf 1826967) (lf 1008923976758116410) (lf 1826967) (lf 1826967)) (node (lf 59928820162629) (lf 7231790286609372577804) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007157) (lf 9003002007648207601732) (lf 2007157) (lf 2007157)) (lf 3187075))) (node (node (node (lf 1335435) (lf 1117004870861127756) (lf 1335435) (lf 1335435)) (node (lf 33538661834773) (lf 12818939916) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151126) (lf 945837292856688660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792886373586534460)) (node (node (lf 13758472331) (lf 123157382332456) (lf 13758472331) (lf 13758472331)) (node (lf 138001394393267) (lf 14966997074) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 111063828348996) (lf 942183) (lf 942183)) (lf 3326221)) (node (node (lf 14429905047) (lf 819754092523339828) (lf 14429905047) (lf 14429905047)) (node (lf 14430101703) (lf 111057922941002) (lf 14430101703) (lf 14430101703)) (node (lf 15772246187) (lf 8560280143281303289912) (lf 15772246187) (lf 15772246187)) (lf 3293523)) (node (node (lf 127005875364007) (lf 9150512914241415659596) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027404) (lf 127552744914956) (lf 120960038027404) (lf 120960038027404)) (node (lf 136905641205941) (lf 1098989367538155594) (lf 136905641205941) (lf 136905641205941)) (lf 123156242235408))) (node (node (node (lf 882786900221427845) (lf 123159664943190) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 103916265447573) (lf 1099000914021089292) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 115459861659686) (lf 1794139) (lf 1794139)) (lf 1007727)) (node (node (lf 13892706439) (lf 15033073704) (lf 13892706439) (lf 13892706439)) (node (lf 33539064504365) (lf 1044926379995160614) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990819) (lf 13556711498) (lf 1990819) (lf 1990819)) (lf 3457325)) (node (node (lf 12550627475) (lf 123157382594612) (lf 12550627475) (lf 12550627475)) (node (lf 15570862216) (lf 120952655151192) (lf 15570862216) (lf 15570862216)) (node (lf 7449731119) (lf 8560235109484052758588) (lf 7449731119) (lf 7449731119)) (lf 3514795)) (node (node (lf 129204361715851) (lf 981897974504915022) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998018190) (lf 891789699281633292) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880247) (lf 127550597431376) (lf 16577880247) (lf 16577880247)) (lf 113262784528428))) (node (node (node (lf 22541129293831) (lf 1135043458626453624) (lf 22541129293831) (lf 22541129293831)) (node (lf 101717107859607) (lf 990873288258060308) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294605) (lf 11409391658) (lf 51133398294605) (lf 51133398294605)) (lf 1958111)) (node (node (lf 5570453523) (lf 1116991671687872556) (lf 5570453523) (lf 5570453523)) (node (lf 1564859) (lf 122608163618876) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 884824) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 120956615032972) (lf 123157516648502) (lf 120956615032972) (lf 120956615032972)) (node (lf 8043708269824413548682) (lf 93467615510536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952553) (lf 909834884116725828) (lf 17248952553) (lf 17248952553)) (lf 3342701)) (node (node (lf 16040452267) (lf 1080981565829988436) (lf 16040452267) (lf 16040452267)) (node (lf 102158438002440724053245970) (lf 1098955282677858316) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 141303956283577) (lf 918841538581725238)))) (node (node (node (node (lf 155659) (lf 119859854393408) (lf 155659) (lf 155659)) (node (lf 102816485367955) (lf 107764958093380) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076869) (lf 882786896731209748) (lf 51133264076869) (lf 51133264076869)) (lf 16846250171)) (node (node (lf 13624270987) (lf 1135030261064368144) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023593) (lf 13154115652) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 134152767569976) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 1220741) (lf 1117004865827602476) (lf 1220741) (lf 1220741)) (node (lf 11953940565910645915652) (lf 108858027212870) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 9002857885863061717048) (lf 16175145189) (lf 16175145189)) (lf 3244363)) (node (node (lf 4362346513) (lf 123159127375936) (lf 4362346513) (lf 4362346513)) (node (lf 59928820162573) (lf 9002677717688710758412) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727597867093) (lf 9002956972751445442630) (lf 68727597867093) (lf 68727597867093)) (lf 3416479))) (node (node (node (lf 872488965) (lf 123159128072270) (lf 872488965) (lf 872488965)) (node (lf 64325524332597) (lf 1004410478438940684) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116066455) (lf 1098959680724205588) (lf 135804116066455) (lf 135804116066455)) (lf 141304224719069)) (node (node (lf 918813498284261508) (lf 100061195714600) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 138001260109995) (lf 14764728412) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 120959433146436) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 12416360585) (lf 837768492375031860) (lf 12416360585) (lf 12416360585)) (node (lf 14430036103) (lf 14965997648) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930605) (lf 8117450201319434911804) (lf 68727060930605) (lf 68727060930605)) (lf 3490135)) (node (node (lf 1035927981061849222) (lf 1117004865827668044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523139655) (lf 7231952416195958210572) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982863540) (lf 9003056054142271029322) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 10939269160))) (node (node (node (lf 4765048839) (lf 123159933378650) (lf 4765048839) (lf 4765048839)) (node (lf 846777897163571348) (lf 1004393986301149204) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 104576584825608357357895706) (lf 134151559610406) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 115457138689183988937637950)) (node (node (lf 44531361882121) (lf 123159932780584) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723839311925) (lf 122606955724842) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 14093533264) (lf 7852597349) (lf 7852597349)) (lf 3309875)) (node (node (lf 14698373275) (lf 9150548929844295155764) (lf 14698373275) (lf 14698373275)) (node (lf 99739700883462732043010058) (lf 14966161496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 1098981670956761148) (lf 16175194287) (lf 16175194287)) (lf 3309923)) (node (node (lf 1053944578863022218) (lf 1008923978100293710) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434513) (lf 8117477196528920117260) (lf 62127843434513) (lf 62127843434513)) (node (lf 9150697582724241866934) (lf 1098993765584666706) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 119857706909740))) (node (node (node (lf 1188972292932182022) (lf 123154966347792) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 135801968418967) (lf 122605479493652) (lf 135801968418967) (lf 135801968418967)) (node (lf 12839492372788973043788) (lf 111062620389426) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 2105473)) (node (node (lf 14161191059) (lf 918834384642424876) (lf 14161191059) (lf 14161191059)) (node (lf 11806492703664705601592) (lf 1099000917242314812) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 15570141288) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 270363) (lf 8043744286519220420662) (lf 270363) (lf 270363)) (node (lf 1679437) (lf 107761266884616) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 107759387934788) (lf 7852679219) (lf 7852679219)) (lf 3457393)) (node (node (lf 131403384971407) (lf 131956428636244) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 103364025614356) (lf 133605361344659) (lf 133605361344659)) (lf 9445854497302812360888) (lf 1135007172595253302)))) (node (node (node (node (lf 1138821) (lf 138549404860480) (lf 1138821) (lf 1138821)) (node (lf 8929061901273753084066) (lf 12818907144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972254741) (lf 9002893894868871446548) (lf 48933972254741) (lf 48933972254741)) (lf 68727329366109)) (node (node (lf 7453250302387237781643) (lf 102258474057768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711622837) (lf 13557555274) (lf 16711622837) (lf 16711622837)) (node (lf 1827023) (lf 12617121852) (lf 1827023) (lf 1827023)) (lf 3178761)) (node (node (lf 1237139) (lf 123159664312364) (lf 1237139) (lf 1237139)) (node (lf 1026932878448541828) (lf 1099000917913403462) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 909828285167910968) (lf 1925227) (lf 1925227)) (lf 3178833)) (node (node (lf 1368227) (lf 981902372551442496) (lf 1368227) (lf 1368227)) (node (lf 59929625468941) (lf 101164465455116) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434676557187077582389332) (lf 111056580640842) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 117660831105108) (lf 4630618117) (lf 4630618117)) (node (lf 11363716797751741530132) (lf 945832893937762316) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108007568553853078) (lf 93469628776486) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153060609606975708)) (node (node (lf 5301985295) (lf 112155286831144) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029098) (lf 1564780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 111063962566726) (lf 1925351) (lf 1925351)) (lf 3293461)) (node (node (lf 12349259912) (lf 123157382430772) (lf 12349259912) (lf 12349259912)) (node (lf 13356277897) (lf 115455096979538) (lf 13356277897) (lf 13356277897)) (node (lf 110016824881924623630630956) (lf 8117477222917199183932) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342681)) (node (node (lf 57727112241161) (lf 9150548943038434689100) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 7305793435686459179020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 1098993765584617552) (lf 8121147479) (lf 8121147479)) (lf 136350381572136))) (node (node (node (lf 13355786375) (lf 131956429054064) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319574676) (lf 1004411578487455764) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510733373595) (lf 107763548586026) (lf 121510733373595) (lf 121510733373595)) (lf 2105567)) (node (node (lf 10035389081661512728584) (lf 837765192095219756) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 139100906021045) (lf 122607492530226) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852564549) (lf 884816) (lf 7852564549) (lf 7852564549)) (lf 3359031)) (node (node (lf 12684845197) (lf 1135030263480287284) (lf 12684845197) (lf 12684845197)) (node (lf 129206509478091) (lf 122610311331932) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 1098981670956924988) (lf 16040911023) (lf 16040911023)) (lf 3260777)) (node (node (lf 59926403964941) (lf 9150566958536455831630) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716465226540220432) (lf 76971720179724) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 66528305946681) (lf 1098993765584830546) (lf 66528305946681) (lf 66528305946681)) (lf 107214061338670))) (node (node (node (lf 9731907717) (lf 9150503874056812068880) (lf 9731907717) (lf 9731907717)) (node (lf 9076653869361651826838) (lf 12819185706) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 127555295051826) (lf 15101305051) (lf 15101305051)) (lf 8658034801)) (node (node (lf 14161240211) (lf 102260219002924) (lf 14161240211) (lf 14161240211)) (node (lf 565315) (lf 122608700489796) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 882796792335859750) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 221199) (lf 102260219052090) (lf 221199) (lf 221199)) (node (lf 44535388921869) (lf 115457848393736) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443662547) (lf 8560235113882099269700) (lf 16443662547) (lf 16443662547)) (lf 3228021)) (node (node (lf 1966254) (lf 8855419057754612645974) (lf 1966254) (lf 1966254)) (node (lf 1089990970752647314) (lf 9932832788) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1153058410180968632) (lf 918836589504331834)))) (node (node (node (node (lf 1138823) (lf 963882483530252364) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 74773166751752) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 1098959680724140052) (lf 64327672045589) (lf 64327672045589)) (lf 114852675792889672658419804)) (node (node (lf 81000834017446539126980612) (lf 136347495268392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94905178124558541550665754) (lf 778320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181712606) (lf 127555966140476) (lf 17181712606) (lf 17181712606)) (lf 3293449)) (node (node (lf 12282159251) (lf 138553498501164) (lf 12282159251) (lf 12282159251)) (node (lf 12027736550504854511682) (lf 122609103208522) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 1044936275599687736) (lf 16040943819) (lf 16040943819)) (lf 3342673)) (node (node (lf 30239724216359) (lf 138553498501184) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793800333) (lf 111060070252556) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905641320629) (lf 8117513259410799607882) (lf 136905641320629) (lf 136905641320629)) (lf 3473791))) (node (node (node (lf 13221568645) (lf 131954482479188) (lf 13221568645) (lf 13221568645)) (node (lf 134702591025331) (lf 990868890211549196) (lf 134702591025331) (lf 134702591025331)) (node (lf 189121973370964) (lf 107763280150566) (lf 189121973370964) (lf 189121973370964)) (lf 1153060609204125884)) (node (node (lf 13892722831) (lf 123158993141800) (lf 13892722831) (lf 13892722831)) (node (lf 1548349) (lf 16375513183) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 13288439878) (lf 1990891) (lf 1990891)) (lf 3424553)) (node (node (lf 1269907) (lf 9150503893848021368884) (lf 1269907) (lf 1269907)) (node (lf 13289160840) (lf 115455969452114) (lf 13289160840) (lf 13289160840)) (node (lf 110016824881924623227781164) (lf 1044938474622943292) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3539291)) (node (node (lf 32438747504683) (lf 1117015866581385292) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 8117450174931155845132) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130791) (lf 134148203937872) (lf 16712130791) (lf 16712130791)) (lf 10939269164))) (node (node (node (lf 13355901063) (lf 138553498820732) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 945837291984273428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 115460130095146) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056415)) (node (node (lf 79724123619464) (lf 98960341893164) (lf 79724123619464) (lf 79724123619464)) (node (lf 532543) (lf 1099000916571226162) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 14093746258) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 14832279693) (lf 9297996782744185028662) (lf 14832279693) (lf 14832279693)) (node (lf 129207314800843) (lf 76974940848136) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695761) (lf 909834882237677636) (lf 62129722695761) (lf 62129722695761)) (lf 3195245)) (node (node (lf 11142328850567594852366) (lf 1135030265225117774) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227623530515) (lf 945832894810177548) (lf 63227623530515) (lf 63227623530515)) (lf 136905775554793) (lf 107214463991860))) (node (node (node (lf 2885787659) (lf 1008919575892967440) (lf 2885787659) (lf 2885787659)) (node (lf 31339772813353) (lf 11946156082) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218701) (lf 107764488110136) (lf 139103322218701) (lf 139103322218701)) (lf 17249050865)) (node (node (lf 1243022085866012676) (lf 5637668908) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1614019) (lf 122608700555332) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 7231925411090868355114) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342661)) (node (node (lf 1564827) (lf 1008918479199895610) (lf 1564827) (lf 1564827)) (node (lf 59929625469003) (lf 134149546344456) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315731) (lf 107759388000324) (lf 16846315731) (lf 16846315731)) (lf 3408249)) (node (node (lf 1966224) (lf 1117015867252473942) (lf 1966224) (lf 1966224)) (node (lf 64327403610195) (lf 7231871355800711905300) (lf 64327403610195) (lf 64327403610195)) (lf 8255135803) (lf 123158390063162))))))
set_option maxRecDepth 524288 in
private def p24845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124c22e4461892611826f6c3031bd912662488498893b124424e4ef186023bc2610c29518413afe1828ebe9d5306647544e1d892a3872723c19b1c8d14ee0cb853a9e0b01143884f0387fe2dda1a1c8b3035e13b41a14f019d160c3a35bc7450d6e041277fc4d90a2a12e42d646bf8f061afa397c7470e5d1b663c186d89c07380c1024efd8286059277dc599061e1bf43bd4ef981c63b5a77bc1e5011a073277ace930ef53bce02c8cf703593bc603084f7066533de06280c100590c3e17b830e98430ba42e1811b04e9300660083ff083210546064c01980210342048c0e980330842108d7287eb0c141fa4bff97fe33dc2108c0097ff106420a8bfe9dab047476a4eef827a17fc1ee844c9ddb01ec0984eeb8c0e0ada774c43b13313b9e21d88cc9dcb152c2a484c89dc70ba408d82709dc304fc01647818f061e0276fc4ed0a293b761bd839517a53b6e60b8d81080235ea76cc6530cb618da76bc2f700720414745830e87eb160c1fa4ed5892a1724196843687eb03e41fa4ed38606149c264449b89221a0424d4e1f8086387a15cc2e705713b460bd81308d8b1b94362431787320c5a767c1311d9b05ec0b44ecb81de0fda764c40115553b1e763840307f632b2763ccdb081e32aa762cab11d872a9c1fd8aaa9d8301540d74ebf892612541f84ebd89ea13c43364205832a081275dc30501de0fd275cc6070571392e33f8e4a9d6f0c141fa4eb580da3ace3ac869f8e8a1a7a758c11b04ed3abe0cb84ed03550aee17382ba9d5b0b9c30382ba9d57050c0b54ea98a4e02540e74ea78ce2164431045578aae154c2644ea5884a1102185c2f70615127e343849e979f25644a98e8912b50de65e78379177e0dec5f24379979e3a941bc8bc09d4b0dfc5e7cbd1179e0e445dc4ea38cb619442fa4ea1823a10d274fc2e70aea15e415e4e9d87020df46c24e9b806e3a5a74cc17b02653a5e26a83108dfb1d1437e4e9582f604da749c7450d6d3a462b385650cd93a3e0cd811901e206bc25c82189d1b18d42d74e8b8dfe1ae637286b8916713dc4594e898ce617ec296846b0c46158c743c78d0f1e1db2742c2f7070e13541864e8380fe38e2740c4d30c3214f273fc56f0832038c08282050d9a1aba73ecd5f0cfa19b273dc301092e12541994e798bc617ac3364e778832041273ac08303811b363c386cc9ce739cc2978531138139ce485852d123d39c605f80de9cdf31fc0d98c3e9cdb32cc2698cb49cd731240d98c889adf39ac6b784d71b9539ae26984d51ae10b8e07c83f884bf0b8c12f469980660c3403486990ded39a6019830c9ccf09844594e6581160d9a731c14502820d9a730c4951bf200b409f818c8d931e6c3644e5f8312037a72ec11d026d357e3018601099106b60cb81ac97b7022c1b448b3832e22ca5e4cbc91ade395c6af4bc997920df41bd8bda9793366c1ca8bc89cb7148c1b48365004e18242644e5989b217a428a4e5787060dec5dd43c5892e03241e24e5581160daa6b6cd6d1ade0e4c5ed4d6d87220e5c5dd4bd997b2370c1ca8d6c9ca7037c099808b1ca30104074802c9c9f17fc09e829e9c9b0b9c3078e4b8a9219b2724c49305ce18443364e478b0603e410c4e458ae613242df85b09c8708ac21080e3020d3906272804f06491a663c486989c7f01340364e3d83ba03340fc45f78c0e19b22f9c5f70ca617ca71dc67f0c6d38e6017838f019e027a71bc68b0de938d630b841f0b3538ce28c85389c6300ec06e80ae9c5f146c0eb85389c5b05440c64e2b861a14f4714c6f90ec31df43b04e278c32166a347c68f0ef2166a385c70b0f0e1bd2712c1290319388e26b803908420c42710c4c50962387e1cf83169c3b173409384348d6b1da435a46a38e161e1c3514e1b8bbe17943364e178922127a001c375000514fe1818e168a7713b4133805d035d128e29f84a30a753866095818c9c2f149c04a8368800f001c0028e1681d702240f181cc81d303ac074818c9c071b343c38774878b15641e24df1892e15641e4463f98b6075464a463d8c7a194431f4009833609146f840038012000c7014e178ade081270ac11b052204c2709c4970789381e0ea8e069c2325a40c64e0f8f0e1c2a380c2ff062d1a2e34587009c1b3364388c2ff0e21382e28d851918b51b063c386c09c131c0c3864e07800e000c28d81c09c0b04740c647258d1e1c923aac00900021384191468d8d1a1d52381c68d0e05380e28c83509c031a4c361471189ba0c5a349c6930e2137fe5f88c7f048e324235dc7870d7537f627185008d571dc43554dfb8152059a6fcc121024a00b26fbc123023e00b24b4c119022e00b245ec605028a117a459c061035d0bce16f82f28b6b08f407682188b5f16d425885ae915722ac145827d051222ca455c8ab12d209fc45e48ab85020a344554df59bea0b3416088f89beb25ec16389009be70b1c4bb4df181da15e410c4def823604da6f6c141028a0daa6f4c6590cae05540c64d5382fa05aa635cc6b1bd2354c6514c6b98d608bc1108c7a9bd7196432881430571354e1128c6c9a770c1418182ff1a6634ec6a48d5306f211244104de998fa31ae647822918d5379e32c86571bcb016402e818c9bbf010c6ef4c2387fa103c6114de385ee105c1854de19bc2378c0178b849bc72d8c6f0c031006a2d7a6efc39b062d) (q (ReplayFast.packedGroup 6 0x3cc0c64f7182860b540b24f6f911a0f344ee4f6d85ce050c0c64f6b82860aea7b4c14506b611827b3c55901920f1a6a6c1151a993ab616c8eac854317fc09e86dd05413ae60a18eb89ecb15e42d8476b8e9a1daa0d1c04b03453d8e29281ce9ec317ec3114f5f8406393a7aec0ed04293d6e09384369eb3047421b4ee1860a0c0c22e4d57828605a26a6c5bb04bd256e1ae814d08c125661aa86510caa11844aac17d1c25254e08e8e56929305f4230493f8d221b0a49cc68d0ded239e24b83c7031a0cac770416f82de12644aa444b864e0f1a0b7c955093e255477d895b02de239c168893882df3d6449f895912aa3bec4ad847712a617ec29686730b5e2524232844b0c461e543cb86e50de2355c6a6893907fe0bcc0b7844c9eb312044aa4f3785ce3cda7abc03d1d0600b27aac32707813d4e19c81329a5b353c60284211a593d4645983449e9f046c09a4f4d895e12fc2d84f4b8cfe18ea7a4c32706793d1e26c85b09e8b3aa41d04f4388fe12727a0c4811e613bee3408efa9cc302a47304f3f827e05040164f3d8aee3aea3b5c76b0ac53ab60a18eac9e77194c32d863a9e731a9c3b34f2b8cea0b447954f378c160ae479ac57d0cd9077e2a381de9e67183c15d4f318d0e1272702c4951c093cbe17986231e5b1de43744f2b831e026c78f4f21821e3c8278ac1451e29113e2ff834b089d3ca66fb82769e4f18442314f25823609d278fc2f31e1203523b9c7730ac537ee03d8dfb1e3d112e22589549e4704f42274f21821600b278fc96902653c760c181329e3713b478b4f198652132278bc05503593bce0b782a09db7153c2b44bcf89da06b2225c49f089625524a7c14508c1112e225894589021262438c17d01bd191e2fd844e8897255449f8ef30cde256415f868112b624e4296844b10e2063c1e882f30dd21bb43bc876f0ac6191c76d862288973bcc3378655127e1a0415f8f17093225644ad852d08ee2f3c2a18945017e384c1e38349064e112c4a74f1792b23bcc3378655127e1a044ad852d057e0f2c4a280bf1c260f1c1a48327129e1264225c46508ee254c4a485fb07ba188c22586e50f293c561aa84609e2701ec7384f11829e18442304f0f88ee1272786c5730b613c2e03d80de9e131ab43774efb89061272779ce1712a93bbe09c811b05311dce37887729db711b44a441e18a8e0782758c4ed1d813a762fd844c9d37060c09b4e978156059a747c6fd0d293a0e0288053031939fe34886949cef1b1c0ed4e6b9cd62de273ac54d078d39a626b8efa89571da42554e5b8a9a15a272bc327086d394e07c85830435392e1818e529c570bdc7154343832e0d0a721c2e91d6138d60ca8e7e8d330bdc34c4de3832e3bca6b6cc011db52f660188e768f43134c71a479f9ada2f623cec48b1ddd1e6e1c18e9c8f1f0e5474d478d8c06392a18bc303062d1e2608d8e8e8f0f0bdc74b478385ee39a23bec51d1ce91dc60eb8e828e8f0dd472b47458606396a39ec0391c8503ae0cc80ea85eb0b7c17a41df85ca077a0e0c19303810c7e17c831e864b0be419241a38322068a0d0c1910341078617281e086a30bec1a84209832a0822103c195040d0bc616f82f085df0b7c17742ed85be0bb2186c2f706191bce01c8de286130bdc184431185ee0c421f3c2fd07cd0c8617c832086470be419143e585fa0f92227c48b089d0ede24783b68897122c22546f18de61bc2371c6f30dc51c563a387148dcb1d1c39e46ad8e8e1ab2009c6e500251a9e37286a68d431b9435046d18dca1b42348c7450d211a963a286a48e4f1d14393476f8ee21dba363c7710d8d1b563c186d48e5b1e0c39647798f1e1e3239dc78f0e751b7e3c786de8e9b1e6c3a647398f361ce236ec79b0db91b5e3cd86d68ed31da43bc47438ed21d0a39ac7690e691d063be87408e371df438d470f8efa1c3a399c7890e651c663c487188e931e1c3a446898f0e1a22390c7870e41193e3cf864e8f331e7432747518f42193a3a6c7990c9d12ae3a684aa8e971d2c25547498e9212aa3a7c75109551a563a784aa80271a5400946918d22004a344c68900253c1e0228700853f0b8414f42a185c20a82226c48b0899109e2468426869f0bec1a7435385f60d4a1a6c2fb06990fa617e83e89847105c6114ef783323bda775c2e71dd5127e248849e9d83065c7604e1f85fe387a750c4951d413b4e0cc8ed29d730b9c75c4ecb860a3b2a733c4f71ccd398e1818e629ccb0c0c73242e38b060b8a72ac3031ca9388e17b8e229c9f0b847274bdb86062f6a720c2f91c8138860218e20917b11f445e41f185d607c21e4c497079107260cc81c8839b06640e641cb8332072a6efc3031bbd116e249845a86db0c0c1b6436786060d9a1b2c30306c916d60cd85b48787125c1e143c1892e0f021e3c497078d09ce174827284ef0ba413b427985d209e21f8c30507e10af617382bc856f0b9c15b42b585ce0ad20d7c197035d06ae0cb81aa8363065c0d841cf8332073a10ac19b042908660cd821887f30c141fc43f3860a0fca0d4c197035110e624a8438886f125421b4435892a10d2138c2e904e109d61748274843b066c10e42178336085a10dc19b043507460cc81d086670c04199436986060da21b5c30306d50fde18283f6886312542184433892a10ca231c49308c5117e249845e88bb) (ReplayFast.packedGroup 6 0x40b62248491092627aa815ca5b14d23ff453080990cbe40ac1d389a8a0573ff453083fb14c940a6248849312310fa622483e8a04f15e4076824504353e5e28c8f97154d40967d881811e0a0592811c42513c940861ce8e64a03f013c2728322a03b3afc25887009cf7125424983f31d7e008425c8e7a90fb1c3c53e487b892a124c24b887b07ba21f280dc0571cf5406632f86570922124c1cf848702c618e2347c68f0df5405e00c83f2a02b1254249849706ce0d9401284bf07f1404e249849720230254293836ca01f0e64806c493092e0d9c1b28017095e1c02805c7690b2d402615182dca00f125424982e283bf02dc0ef50058e661bda801c6670cae15a2785c18b0922125424b89cf13fa0f3c7858884a0033cb431047578ed21d5a7ffc49509263fea7fec5771d7d3fee07783f285c70c141714ff980f607fa7fbc611029e0aea003c4d70eea1dec36686fd000e0c3a797c6750bf63cba7fac6830be917de33f85f6927324e427f45018bb206d42804fb3899e3eca7f9c29b039d3fc602781a09f2f02041c08f969fdf12fc0e74879875e21e27ebc2a31d513f5634185ed1f9f198c2b449a987b6119422d8449070226a27e6c5970a5a13f27dbc1cd1f5b12dc0d64f7b8a4e0daa7b2c38f0abe14e27aec1e303592d0e0408383013d2af60a28486955b05142314aa38a32157c7e64a7d8102146453e4a9d89c201341914a8d84c206ba0d1c4e3034529f61c1835094ef098410c4a49823a10ca513c5a90c71257e2e68f7a92bb09147b2492588a23b2a475c67905e20c442ee4785849216ba1f4c0e70ae20fa235bc2c511bd0c46378878483a30c440e88a270d6e29f246bc39d1f6d1d3e10386d18da21d3a35bc6b7150d1d9633c82f48d6f29cc17382e905d63e9c53b829d0d6e23ac46b819f112d1ade0ea8ab6862307445468765150629f45138b430d6e289c7ae80e3124a2af41158310924b00e40718f5d05ce0b7449289298dfe1ae408049258c6a2ab455b83910f0d1ade5138f5d043e091c1248a49157a038c188c4d70072058c0838aad0d6a1bec49283108b371adc2cd4925870a2a723b2ca270eca3d744928a7d14e6097417382e9150e3e9c53b829d12ba257c16888ea924b29f4539825d04f63d745438925049e24a4551840302be2ab2492c22114e6097417382e9124a249c16188da925329f412782510b4a24a250bc1b3142d3d767f9841d168705745244a97895e12fc2d54929956e198432c817f01de15dc1fb815f155a11847e78a771252057431d492985ce0ba42d7824d150e187414e895e8ecb3fbc3b2477788920fa23b2ca7d144e1d945248777044205745434777949229cc12e82e9022224a23b2ca7d01c6088c76b41d19f5a3fc45468a2715463d7410f81d1157a09145248b430816292455b8ff70e4f00e4188853d8dfe1ae408241d1956e3eb4551856d1fe2289c7ae821f151a07447ea8a4905ce0ba410e80e10a7a389c3d08ff48a7b00e420486b683a32adc25f81d114ee3eb455184090a361c9c0028fd714920904543861903aa14f437e8ff706211c9e25f81d114ee146c7d68aa3081215b410f876514920904543861903aa166c29e87770e4e1d841f48e81088e0dbc54b4765897e3eb455184090ada087c3b2877b1ff2166a3b2c56d0ec93fe630c86171feb2a1c7f9c16315593d767d682e705d208547ae821701c215e47f982dd0cc219640b186368ecb1bf47fa836f1c4514f63b2853d1fef0e1c54e4ff588161c9c37e83e91c46111c54bc37b1caa2a5a7f9cabd15462a345248a87156e108401c82331c4e1ade35b877a9fe32a347f7c4d5156d3fb600c8025015d3fae28d85389fd3007c0574b4381c22d0a713c40d0ada389a0e8c2e705d607427cbc44906a529ce334865914e63e5a7f3c4e11fcb157c27f4fe380d61d5675984fe80070ebc0018e090ea93f8627084fe9fbf38241a84fdd8aee3ada7edc0e502093f662bb84c89687039417382e91f5a08742bc8b429faf038c0728a7d1f5a2a8a7ddc1cb1f7607227eac2e705d23f4e076821c92db0a0c4b64ef988423be27e8c4bf0b59074604481d09f9f0b9c1758527012a07427e6c3750a713efe28d874894e73efc5394fcb8a3a0d427e4c0190e013f1e00a87009f8b038c1158fc11deb3bd45ec4fc1899e08ac7e04fc387ce1c9639287069f8315bc7d94fbf85d20bac7574fbd8a2617b27ddc4b7003e06c27dcc4db1e0d3ede2288e549f6b020c28e83529f67174c20c85989f63137470f4f9785d63e5a7d7c5770b553eb617382e91f5703e42c1821c9f53010c3804fa785ce0bac7ce46cf8ade038c36782871f4b041477a85989f4715e410b4fa180fe02827cfc5d302dd3e7604481c89f37138402683249f3315c407383e68d9f081435b86ce9f2f15a40fb4f958aee3b2a7c9c05503513e4617085fd0e993c7e33d818f1e3d3cd62c08f348c4717f43114f199c260f1c1af8f189f1f04740994f8d811e02141d24f8b815605aa7c4c14f0c22117a7c3c0b9017600b27c2c685093901de0a0813f00ee01cc0164f438d023d0a7c1cf0905e93e062e582788dc31b643704f7f9bee00b410582749ca302240cc8e509ce73dfc739891a9eff39cc505853313793df61058f249ef7049c21c4f798b6e17727bbc13f02c93dd61bc879b1aca0e546d44f7381ee))) (q (ReplayFast.packedGroup 6 0x423e7298278a11b420465983891751422e23c8636a113038c73f508780c206b2842c2a9039d420e0768218a0cf3acc0354e8f9d1e388a482c143057123ee1ce8bda8dfb1bf483348f591ea0b3c16088fa91eb23d41648904a1030e1c1c78b9aa0ff32a41ca8ba0a0fb02240574db19b1236c41be8be69f7f00cc02581a11f7e01aa83dc03b015d41e62b78e68927324e41865077820e003c0504b4981c62d2283ac01f039941ce09f80fa93530bf44d446cf84621b3a715c4d51c55389e1198e269ecb13347b24e35845638d2838c41520c9413607a904c8eef101c3bb4e038456380a2fbc2e70bed3f9e2668fe6889f04f422741c183ae07020d1c1b703453da623d8f689e2b11ec78a478f85ee1e3a3bec1930ef941be05f8e74917b124c45e506d83360664835c2dd20d3050c15e506789a21e0a0e0c07f0a360702832c4d7061d418e228836aa0c30d6406183c29eb717347ad505f89ce13a4336505d8af208fc2d84f5d89da3d7212fc5b904bd416e23b8f3088bf051422f45858cc619742c28ee4a0b305ec0b350578a3e0db282ac47b07ed016e02d818ca0a72fdc1138c72a0a302ec0c6504f847a08ec0b4504d830205fc825cf3504354126824839106f634da824cd2f06fe34aa4ffc48d13fd15462a884c8a08f14bc3398562a08b15e42d5503f8112073a81ec6550cba18da80ec67d0bd9405e0558e709f93100420c8417207e2c224d2c375075e26925abc4b11f912b46595901315a12d262b78204967708ac5404b23892a124c80b901c93ab0d4c0c084f9207a27545918a3d05f603f476481670cce195c24b84f9201e2c7c5a7856916ae2cba591c9d5207a3ff41a986670cae125c27c8b23169228e459d82fb201e3b2458d8b410ad22cb45abc3af0abe272a5a4c35313aa13e42128b4901fa0bec8018f0b14692d261a98425092212545268ec913c92c8e1a98b2307f61094598c491092a2792591c46513aa3ff40c084f914720bec07e816693ab40f47fe89d506a63ec453786670cae125424b84f90ad22d245988b3b16462d5c818c55f075e10944e84b498cce195c27c85690922125c5a48a15208a2c6c8188b2ca08b125421283fb0892279c2af8b1896932d24333865709f215a4248849316822cb42af8a0296931254249842507f6278a4ead03d1f6229bc7fe83530926125c27c8b1f16922ce42249003169e2cbc2af83af13a91dde0728776a08708fc10c5041857e059281fcffd15f540f61a9831909f20cf281dc5790b5940e65268fff154d40de5408227151540d65518a9aa06715740ff50199f624062818c55f075e276a701c0e30ade380c7e0502f9ffa2a9a764cec915562a9c20c8ffd158140b620f841316a138fe0188e3e90f7037c43d4353892a125c1a9502584c20a6280fc0fd030e04ca7f9c0e508020412103c6cd032a1d2410385171fe53f9637c87610a693efe35d869687c7125424b83e29d8b02240e64e7b825e28625acc6a10e112bbe13082169547124c24b808b06d929be249849707363992534c68b1c81296e0c984cd1f7d295e5ae8b590c3a2bba527c219057928565948449168126a607385710e9d0bee5268abb05f62ad43338657092226a47ff8ec50ad22a842af89ee9353404c53d900f13522a42295c52b09f926a61ca8037099a0c340eb807f072a00dc4d449ed87ba27224dace29061920ce1d7901e8ecf0cdc54a42fb85f62aec55a84cd10662a6c040838301421a9c3b38aa3154126a637f86a701410686271804b036e0682419ca9b005e00dc55d8ab5152220cc50c438189a20c3217dcabb03b20e0417d888982c22a2a419c337152a000c550458b825e2a121f1c4e309c20d4e53a8ef115290bee55a8a5b06a60bec52984d1006e0df418686f51c1e29741d78a7d14dd0f862488493204a18d424342fb85f62ad481686670cae1254249849714ba0ddc1d783e314de15a426685190abe29f441989d513a21c34707869306261a343ae8695139613f429a856b07c2162c2e886151d7e16ac61443e38922125c4d1435394b62ad452b83531112294c5378497092a3bc45278337142a012c0db802f1cf629840c8808105f640b4266851907c61d4c7f28a5c87c71a241f18748911329bc52d8ab506fa0c1c04c86670cae12442b48a5d074a157c4de435394ae0d4c5298337142a026455a86670316195c2498a5d01be29bc2b480cf0abe22221a9cab50102134401b837d061a1bd470789b506a50e061c089a913da29a2816c495092e138c2708a4f1de2295a532c5ed0ba627c24f6ca71156a195c248866514ca17b42e99030936b146453749a9870226a4817902d136921ee1d780cf10f526d67ff86570cca124c2f689b5206611241fd89eca06712445a29031882227c250eca1d066e2c324dac49316a22ce420289b4a05b26a41c0902f1ffe1244249902d16a22d144ddc3fb137540b655a85d316721014816502f956a2cac818902f0ba62c7a818c6570cca17b2817cb2b1ffe2c6c202902b892227c27cbcfff15f526ee22489ea936b11244f649ad81da086a4d4cb23205e3ffc59d8ab50cce195c24a849316ae0e0c59885690abe26ec4da83dd13590e0655a902b20622ac454d8ffd0cbe0e048198a9109a200dc4d4830d0df23e5c5a049a9880626a2819c09907453e5e3878f96a0633c14817c099074d) (q (ReplayFast.packedGroup 6 0x42b679a82168fcb42b442188670b261f92856c9b1108216443ef49b18b1e42b24d7c57f0af619b249ec9b1127a16444d7515b89da06ba8acc71b0df1455e2ba85730cd9455612485e91d19348e0c786791a460bd28a9c607057945460c782d105e5453e2898568a29b063c16182f283c328041628986816f02dc0f0514b8b7e16f426440d7831e035a876c2951c8542ae2e09093864e395c847c183078d421e2898ff48d472d0c3518a7c81af3e0c06b5071864e3d9a80bcb8504562e52628d09318a13da6013836a91cf02fc83783010a9a384c24b867f064e0ca42b483390a260cd406f9017014602a40e88f6920e212fc26185cf1bee239a838cded1caa063445e857b0236173a7b4c67f0f1a19b43028e549e3f167480e41d1813207426f9c5c1086d01c61f7846280df01c4000806e9bab0b547b549d5895e12fc4ea4d839d32059a6bbc10f02160bac67b818d02823c824eac60321d925de0cb81f0926b0b241678976925f063c17948ff88d20f746ea48f79f060352471cd83080e35da46ec30305fe0e823b9c57707e11c4e389877311c60b0447b4773859a0b0c497471391fe37cc49a46b7879e3c7a34ac8dd0d6e23a2349c65d0ca215a21efc5090a1e357a093c1271eb638745e4908e876f14342838d5e8213275455a41038cf61dcc177400582120014081401385fa0d44389869300260f7c34a417782ee0eda03bc11100ee0592713c4d31c4d3ae6019907099cb1a1470b420d8b8e0832482c60b12092f4630290aa979313dc8434bb58c1a3da24b5c2d91d711d3e0ca874e92c315642a681f6915b22b44b58961131925ae141828f12d525861438960976733940da8c4897630e3c1ba8bb08e8f2f243a38bd0975f2ed45d98387071e2eba5d9cbb3072a344a5dacd211a2a0e245da51498a6a38a4184514786ea34428a2cd67194144c68988cd6a2870f2c4174b9b9736075c62b51418d7e1baa6b3d14322812f465e883770712359a5e8cbc106e22f428a1c1d903aa2e4a8a0d133173142fe85f8e1c9adb04b40c64c299ada300420b83fd185144fe02a910c8e831d0437c4a6994d21bd289ec40d177944be8978ce6a27344e4646513ba1fe446a457c285115d44a68948283051e25d2278c4f1035544e662981d7172d44c65d081d718b943fe5dc913121fd23be47e828311dd44de44c889f050a2252456c8c1116e0a144565135991a2df40d98c4ca267075c0ec8c54a263075c8914bb997722d7a897cc6103ae2e925dcc1d716cd1d1e3a3838f070e2ee25e6c38f06ea2f32896c3cb13b9446e88d8b7ca25734ac09b5129933a0a1c4b35127917622c414288d29f97020c7e551258366313a73fc04f1cfd448e5d381b71721448666e8bf9081a33b288fc9690261447666481b71885446e62681b719dd4466025804d1881445e147828711d94456072840b1dad444e0199078a22335b46008ce107fa33a2625cc4b16f62d940da8b6a989744440dc81b31895444661d81b71915443e26a84d119dd443627881aca217335c1bd8cc29cd300cc7344fbf836e3efa884cb6d193e06dc61e5107849604ca882c5a92209289e32e86550c72289c882c5a11dc9440e6428b7503663112880d0fd16e943fe63281b7186d43f666a81b71889376e4b4813697070ff420a8b829baf375c6bf8d8907fe35e26ebcddb07fa10546eb4ddb9bb610246e650f58b0643d287dc24f0c6a095287cc4d51cd9438677489909eeb2ed41bb8d1a9a6f3dcc1f94d2f8b6e43822b0c67b0ac134ae0c180de8f371e6c1c283731a551e6e69b83711a5d0a7e18082ff067d025e0bd8183012e25a212fc25f02ea0a7a1bcc3791eea1e6c1cb83931acd43de1018986a1df19e48774f7988ce1e626ddc3cd13b5348e1888f789a3f347c2e98d229a3b34746df85d51b7525e62fd8978a1eb03e41fb50f3822204c2878c32b00c542be32e8663215d43be338899e85e319e417850ed8b6218da277c4ef066530561be8c14a1d72fec1158c78a1d315e410c50e7817e0f0a872c0bb00c5438e02e90d492cb16dc4b250e18b7225c286ac6690cba199c32a90d4a1bf021c042818ca1bb03d41528214a1b714840e650d98406353286bc0910319435675e81b0a19b25a4866802ca17f049c85f8278a1a7120c79850d18a42072a6cdc3cb0696366a867c65d0caa18e2482c2d504222412866c10d02610836148820c8ab712e425f855a8f33123c22785ff0f31432e13a8273024606b24d4c195135143260cb819b04e5431e2908ec4a18b0b6c31c47998e761e62273c4e70a2915462aa8550a187084415c4c27984e0ff460a50c1860a0c0421850bf83360c142c184c88fa71f443e984c8a17b046c14a8136841b083479250bb846633a2149c6550cc6167c14985f0827b17fc09e844ca17315dc2d850b784923a3285ac14502cd42ce16285fd2163163c31049c5811a07324a0c9c50b262502857c46302f610e2856c59502dd4276338858f213942ae23e894e8eff1dfc2ee50a9824e09e208ac115084d429e66c8bf3045631c25acc04d1f362d6403550a582f609e2851c46108b6052475b50a19d963a823bfc7790efd419e02690671fc1427e156818ca13b11b4313509b829e051c1fb509986fe242a84bc2d90c753fc62728ff0944f197432a8a26a12b01740d7509384562fa2848c1630741) (ReplayFast.packedGroup 6 0xd1428489fc869b278c2158a23066a123c1ea843d024a12344e7882f1062248c1ad89c9157e122c8b48aa907d6132428b834f161e287c58e804d06421c14387834d06ea2d321a7c48f07aa049455f842b12462724208834f1426250c510434f891e0f5421e8125091a273c417883108560d6c4e48abf083210448b48aa907d6132428b8a23066a122c1a78b211626299c0268321008a1c14380870f06de0d321a7c48f07aa12340928abf08560d6c51183351c3e250c5128a5514b20ddc1a7804d1c120c824a1c48f1e0e11e44a189de9447123c1ea843d024a248c215835b13922afc5a58a23164a104420c8b5314d6387c7838a4108f22d6c067802f13be456429786a29553118c0bd8433066a27765a583ff16790d6e247835b13910d8e0a4802c86b710ac491848f106220bc24689cf024a10f41ea8abf06b62d2c1a283ff065e0cb41b18b3c86b70f54215848f106220bc24689cf024a2afc4ee83eb13c613241b1835b1f8d278e246848f1daa273a4eec42b066a123c2468a49139d0d8e1f683eb08a213241b1802d008a2a64533442b891e049455f89c90856275e4eb841508220ffc580845115f1275e57e840908362cdc2288b4692930a5c09c442b93ae123c491833f091a273c4a4842b0265275e2478125157e250c5e889de9287123c4e485950222250a4a4c48f157e0f540928923068e0cfc275848d139e0cbc4e4882f106245a44a4846302f605340a48435005a17044ee85930226250a491cabf07aa10f40928923091e2724467833913ad233e4678b4a93af123c4e4848d139e047455f8125091a123c4e784371be6194c32d89dd0b1e277c23e848f157e27742c7863713bd248e247848d139e0cdc19d803f16962724380841116a611e44ef811d1be6163c4ee44738aa20f041e3835f0306457426443bb82fa0eec2314125891e122c2468125124627d44e98473138f10cc21881830cc60f1a491c48b091a248c554848d09163bec49189fb138e2afa491cefb024a2afc4eb843119ca0c9c49149d78ca6385a4b9cf6909910496245848d024a25cc4eb8efb13f5275e092848d091625cc55f8e170d0a27e44e3c58f13c525ce0928abf12e60c9c4e38ce51245271e77d812492e7339470b86530caa1a0421b908f1247123c24589d7138d233e20a8b02824b122c4f5848b091e274c2398f67124612344fa8f5b12e60f5455f81251372418450183d1110e439c05f83c70cc6147c21b836b21c6005c38088cf033e2b1420a8ac2a0c311cc247848b13a612344fa854d1cea0f048558183011e0dac5028e570a46163c2c98653140e43144a841258916123c4e984731ece248c24689f51eb625cc427830520c245f40c18df9024a0f1c18a90d5067e00f44678bff833e2ffa8bed15d1cae198c2e283c106ae13224a4c94915f2108452f4949881225228bdc3c10786198c8bcc183087129461e083c30cba05f42314955891a27f424690e708ba221423c83d1136525262068a5088bb0f041e1865d1291116e22d845d0cba2552793c14f1e4d45de24589eaa2eb12344f249d7891e122c4eb50afa15e0f028b4c6090c1a1322838c54d1c2511be2378b01070e2d52237c38508dd2aa667289f88773198c1dc8438947f0e2452149d989d2171426449d793ae163c4ec471d83c62f22221c36f07160e3c3808043147d10f655f8ab90abe2aa4247843d07a61c7439a8442887b2ae455f843d151e2ae41c78a2906de0f547d4443d899e0e1c21e8aa89cab00fc3804aa59e262212509ca1f0832284a533ca6708322d1a54cc411083e298a48ac71b0e091cf61c68a4288e7123c245848d13ea0c9c4e943d587aa12bc55f89150e7a2ae42af907122b211cc54c8e5511ae2a940b18a890c32057c23b847d149610344f9447388e62aba8acc48f06ea45a483bc3d30e1b1c6438644738abe123c245838b0c2e0f4c38e874308e541c62af848f06de0e6c1e987171c1e45a454c4fd7891e12344e789ff0a9a38ae341856894ff1a0c2e085ec8887174c2468442924b1a7c037473d891e2ae4514855f071e0f4c38e8735091a1cf4554491587aa136c559473d8ba6110a1eac3d5151d11be1c58b04887f022c057443d891a10542e98309200a10f21a7c48f09160d3a1eacabf15720e1c26583d50dea456418443d58e420f5420483e487ab2ae41c38e0f22d212c426583d508de0c2421f86fa88df105420d873c887f1d0c39a848d087e11bc39ecb47166e249458e43d595720e1c707916907aa12bc2478a99154a292c2108e2300721bfc37d86f70d721a9c3a1871907a611bc557845111ae28a4838873d1512076411990768e7b388c37f86b9007224540eb873d14f23f5c53f49159c56245428d8a78a0e3157436084af0a5e245453c81c103ba07e248ac48b091a02540e6836d20e22452237c48b08dd0f561ea9159882a2aa21eac0cd09960f541c38ab887cb122c246856d07c90f5624783d522b20c228b9c08b005945c6044802c88df185c237516f8e421cc28b6c7350e0d45ae042808b1c2545a6247848b0a320d328b3c06b0d421c7a1a7c081069d459622983f707e617147ac407380e604da8b1c02f00d5458619a839921cd457e2ce85a30aa13dee17485c30cd9143604a8f7a8a0f143428384c89bcb006c01380ae836337940d8515d8b9210da7b1c2ab1ec5)))) (q (q (ReplayFast.packedGroup 6 0x6220f0c1250aee03cc328845f01e6049431786510caa15dc1dd83550c9205cc321848d052611dc1dc8a0113ca12c432a85870d0616bc4cc890503c20bca1ddc3c10776384a1dcc48d13fa28044f2857713662af4296846306bf0f545a68b3f1e0a1004536429381e604942bb86531d4106268bc83c681e704941de80f30aee0624193917a831304940798577077a062408e83b8831312241f540f3877a049407984dd09b23d22079c3bd08860a4c70b80f3091220ec0c44293860a0c0c18090ae83131544149847322d213241af8e13031210a433644439c2e03cc8bb43bd9c2e03cc8ba435b932e0a3c4654329871e0e2458240f39c2e03cc2e8835b024a122c24689f506520ef421e85ab09ba11bc4d98355074110f62ba857708bd0ef61ad848d065228044238849091627d40928489077a137426c8e5b13fa11ec4d98abd077e114c1e8852d06c21144442844b017e38421dec35b091a122c4fa83bd08f626ca1dec125065203cc2e885ab0aee15d4232848b091a0d6c4fa848906de2af455683bd1bbe1c0401f8e71110a0f444fe854d0ad2455c19a8189078d0ef6245848d06b627d409285770aea2ab41b085730652280442388490912114c21e854d077a27f4296844b1c210ca6245848d06b627d4194847d0885116638087468887122c24689f50c0a18ea194c48b091a27d430281250c6a0ca41aa89b308de13746ef83ef88861cf45aa4329a14615dc22d41d1829e184415c40f39c2e0d6c24689ff108e212424589f5024a161c324848902e6190c0e88a0101e6169c2cf855113320fbc179c3290f2e1bc417940f39c2e0d6c2468489024a122c4fa8849108e27fc0e88a01028a252c07985550af616cc22c82cf133115ee24685790aea308415c8971130e0b241018ad28aab0d6c70b848d0912049424589f51092211c4ff81d101e6280415f84590b6615d42468e1706b627fc0928489091627d4424884703a2280407982bf08b216cc2bc8c2112e2252c78a8aad08be26cc1af81631c8a15544fe854d22ae392487b8a0c8aab12341e88aa488b3049424684dd09b215ec7eb89fd0aaa2cfc2058b0481e7122c24689f5028a27fc09284890aee0fd475b85b3184203cc25784d91fae27f422c8611057a3db406489c483a30514302915f0b4616945e888bd08fa0d7c79e8e4502ce19b46ef81d08af7049424684dd09b23f5c4fe8555160a29b45758f3d02c22cfc2018b548aab1234297891688b312344c3894b12e2085c1018adb0abe2b72194c8471092188423689b306aa3c541e0832922d10fbe2468a0105a2245a1adc3ef03060d6c22c8e17091628142e08e5688b30d6c1f78183024a161c325848b02e6190c70b8851109e0c9c387917d138e10e47ca84f9026a09ec188899a88730cf472a834487cb13642b4435b9c2e0fbc1ad857b0872116421483c108a20d7c2e485c10b9a0624244812522ae15541f2870f89ba136419e4555824a161c32581730c86155400d84b510b61fac380833d102213e4142831185ea0c442ed4555860604942aa847288b30d6c1f78439138e10a632d8429077510e60c48183091219b4193843908b20f022bdc35b06aa3d522aac4dd08dd117643583d111a1114e50783871421112e59f8b0508160e245368041148510f6244866d08aa2aba215c5771d410fbe1ad844a87d7455c2bb8573030a10d21f2c3030aee1144264849d10450f565828b4d07fa103c59f845116a90efe09284dd069f0d3c593837116090d6e3318952869f0dd41c38af2866319543299092852712e425e833108e504960928293069b11dc24c43158caa385a149c125157e0d3418a834f13ae0a4c4b08e12852712341a68293064e211c194835b060a0d3c1ea8abf091206241df83e51d7615ec1f5894b0b2616544ff8e7d14010fae1f2834d018612341498327108e0d6c182832b01de044c01643e583060d3c1498abf087a0c547a988ce85270d6c182834d157e049418a834f13ae0f1421e88cf07aa1224246833f08ba0f041e184530cc619a42a681830186395c4aa8847124228042a8858f0b2a0fbc4ff894b1eae0a4c4668eb117fe25c21adcabf024a0c541a789d7069a294455f8125062a0d3c4eb834d07aa123418083270652211c8b48aac869f0d34246835b069e0d34246842a869f0d3409283d5091a0c141f2834d091a0d6a18ac34d024a0f542468315069e0d6c17f848d07cb27941f5883b08e50d3e246834d087a0c5455f834f07ca0cd4215c9c713c90f96246834506b70c9c4f2434f891e123419b833b1ece2c5459e83e50e461c0c18f8e4109be3c5c5634315887a2afc18a835b0676277218acabf07aa04941a68555069e0bfc21e870f12460cd41e090e70786198c21581830186031c72b834d0a9a0bfc09283d5091a211c2a889fd07de00b41e883151365248e5a5841914d51c3e2aa82ff091a0114077870108f61174193832b108e00b48b4895a885712343d38885064e0fac239435b957e0f54092834d0aaa10f4246842b08b6387c783835b12460ffc59e870f1435248e1a6843d091a2d2c50f870f866a458406789c7110915561aa8701008a2a645338451085710ac20c840d166d10ae53183ff14bd0d6e51b83ff14750d3e17f834d024a0f5424684b9097a0ca42aa847307820f1c1aa80bf13661c04442803f07a2) (q (ReplayFast.packedGroup 6 0x25c42d8863c92e33e1441e496f8a2629fa4adc2951e9d2566840907e92ab25545fe822917d52556113823318f5254e7128166928735ac6df8421183925066b88c1f081636da49ec09306d910d6180832d1fb210d249dc5cd217d24c62bb85b284d709ac84f435d878a0d72493c38706ea329a491c4af1fa1248632180f91c3924161bd8d1691f715dc1fb48e9811a023c29448cf8cc619542fa48cba21e32cc2668cb0908f35dc09a479b9a5a1e6c6018415180d1e6e20b84191a651e5e17580c1012606323bacc17082230423b4c09507491d2e1c480370619015e0cc8057060200ec8b84741866612dc1b6473d844e31da39dc3cd131d1cae822824e8e470f34461470f80720c32381c0bf01720da2370c4d109c624e236ec54d09dd1b5e05f90708da7047421ac5c108691a16276864a8d0312141d5464d850e249a325c11b2129192678080048c87173485442c98592080c7af86e11a990d761ae8ef08c3f07740e044558a4611541b54597812a149c0e6452b935e0fda008c42509c20be42e983ff0ada187c008800d064a1c1c34587030ed21d4c3a5852b0b2d187e2b684e109a610942e983e70e461c8434687751f9918361c78c708b9311441fb457b8b8643b22bacf0901a515ce25784bf0b6515860b48fb102c91556498893b058623a229ec39f1e0d123e01c853c8913080c682447f9e6a0872217c56d01ca3e920b8c1e9035903ae217833281b3078c7d680ea81a7034c0b880d888e711cc20f841319d111ce676841919c511c605a86b688df182c8614463949a2cec560445b895a12e42d94453835606a425b9074889705ec0b2425f8592097a221c1c9011a435a1f7c3ef17ce2f0c1c38bdc887b24f44d8894088571e6c8248d4088530bfc3a3438d871a0e2c5e043ef87de0e241ca8dca87df36241c78d7086630e1c19843eb83b22e5a1f2d0c1086a06340778f8687ab0e241ca8cd687a70ff420a8be0877f371c1bb8dac877b0ef45e68d9707062f5a1decdbd17c60ddc6d243bb896e12bc28a43b9897612cc28a4363897a12d428a435f833225da1aece1d11650d6e79f816486ab2e6c65940a1806a02821a7c4e309fd0d3617382e9047a0852198c3070f3e0e241c28be4865305547124321864230b46bf840b1b990c866138417080235e2188c19300fe1a22179c1911cfd0a4e19d8ab484bf0a0410185fd0b22097c369823484bf1b5c36e825e82f311a43ce41258e761caa079c24d049204d2024c049069a05e409284dd05e6122c24780f3009212344e682930e0200fc7828f8e852711fc70b8ce50ca610ac2d5417980920a4c179848101e6123c24589a1069e39940bc42f389320122149c34d00910626883813682f30bcc51f8b04829b05341b14173807645ca024c48d091e03cc4e7804909720cb40bc404982e60a4c24780f30916274c0c4847b134627240248831105e04948b484c90aee2ab45ed82f306bd05ce079848f0526122c4e9818908f6268c23e89df08ca012409285870c9a192432184bf0b56263c0b9834709f2144c4ed852d0c3e3a1c2b04179891e03cc092848b13a6062423e80490b5612344e785c11eb105ce032848f01e6049424589d3031211f423d89a313be11942c386490c860c441c383890c3e1e54356817300f621fa0b9c17302f20342188c48f01e6049424589d3031211f402484bf0b5612344e785c10c1a0a4c23d89a30912283c03d887f07a2276c2a483110cd90bce1c7838714590a4e02480f3091e122c4e9818908f61c0401f81251e0a12347c789ce83130494079848f0916274c24689cf00920624417843d10622ed476a84c8831306240248fa90312123c07989a300920fba0f0c3110ad10626079848f03120eac07981e115720e84246848f139e20bc24589d310622ed405380ad1bf20dbc24482930c223e241f689c905e62abc547841d14950bce17380ad1c5a057467b89c51ed50a4e247891109163aa45578a8f14f20754544815d1496107401c84710e821e1a0f0c48f01e6062623789a280932ae409284d90092157c5594049831203cc247848b13a6049426e81e108de268c1ae83ab106220bc24689cf13b60f4c38b868b015a0a4c22f83ed005a0124197832115250a4e328865d07c907860c484af01e6123c24589d311f628a40f0847b1345078609284dd0651062609284dd01e6123c24589d3077e268c23d83a081e703cc19881e1031203cc32a8651024a0bcc149895906aa18bc70983bb0b56060c79e85e702690a4e179848d0526211c42481e1031203cc32a812513660c444fe83d1110a02fc78c43118d0619fc2d542f385261234079812509ba078418889b308de18bc50083bf13ca0bcc1ea43118ca23c52179c533122d0a4e1a681e181e60bcc0f08189091612341ad827b05250bce079848b091a0bcc19889f485e7078424680f30d0e122c1dc89f7132e0c4409282f309b22d6c27d88ca87730cc40794311824a161c32581730c86157c18842f381e61a040f085d1031216ac09242938ca60474850813483c303cc198848b091a27d434289f8831303cc0c486810d0a078409285790ca6161c324848b02e6190c246829313f6265c4fc849908ca0bcc178827b050a3c944b742f38916123415f82c51bd62612178c6211e5a0bc20c4c1e1091603cc3298655024a15dc24689f5064e) (ReplayFast.packedGroup 6 0xed641e8301060a257c1e9852d074619c42fe84c50966113c2d582e10606163c42485bb10a205e41ee86e51b46363c3a883b5140a20c433988588747113c1d186f110510e8e2278301060a17fc4af884d091a17e429683a310860b8418187150e5e21543ce88610dca127c432867708ce1d442a088348e5f113c4f188608e2b11944cb89848bff113c421886113c61c544148985089e21844f188550a5a0b8442185f90fe217fc41a871510520e8c233849f10c9119e170867708cd1c5622786f1928a21822ffc48b07460c841808303060a0f2433987dd10ca1bc433b87510e5e04548bd884c8bf30c0c18285f90bfe2ab442a46f18a8e151441a867310c9193e4ee884c889f113c18288bc8c8f27d43d4444f9df6113a2b1c52d06020c1432744bb9776191c5ea44678a861e62227c8510e2a158c412876d0a5a19e441e8467098a12cc26084bb0ce620c422787b50e7e151c37887db0fa6453440c45638e2a158a3b7c9dd10911c561b78a2311b904561ee81148c9f16dc2dc87e88ac71c54412885913f20b84296832110a2122c2ff85bb140a1ea432783d10ede158c29887c68e2b20943e0883113f21c5442887b585c214b42dd8f7910791c562a188588a5b14b442e46d982be0e9233dcc1f0812302a296c49f0a5a3bec433464788122f72296c4c5096618542d58305108214b417f8827144a218a296c52d06de26c2296c8dd1df6131425985ab104e218c42082ff060a219c236852d1ba636142048ddc87470c0418285b7074516ee18083050b6e16e44fe41778e2a1b941e5834b02ee191a24dc2d51aad0f4e246848b10890e8e2dc87f48643277419083d31f0a21241908f85132e126c1d1885107ba0c841828cdd05fe0c14763449b86423e144cb82ff060a126c611885107ba30342098d7489370c844b843d386420f4c2dd849b093220f224dc321098a12cc17f8305087630a442e849b0b5516ee1908997098a12cc18281110b620e8c21d885d10a6126c43387e511fd0e8e059815d07450f4e19084c509660bfc18288371092126c4a2849f109a16ac514432193b6277419083d3102a216451087b5141a1ea45028a2d091a0c0c182816302b2283c3f6876d0b7619ec0c7828305ea1bac37386d90e9a35342fc8201155a0ae442885ff0ffd205617f8301102a276c4ee8a210641276e24f8ce513b5283e0af895a90973a9421280e70ae245bc1f345418a820f021e9c84b141e0f4a516c2df05ca14bc3ed4a1b9e4e1ffa502c5430a8a20c41e487da87a7281441283d31095283e17f8301060a286c5168a0f070628ec5de4a1b86020c1451b8a1b06fa2f7c2128bc6947710945db4a0f85fe0c041818305141d28b61ca837b145928de17f8301060a35e42128d5a945b0c041818305178a10945e5484b93ba0c8240cc1f30f510c8641b8849093e3bec4268481103e0bfc182884b0a5a0c846eb81111031283617f8301141928a6425881f144b14b46eb4a23890a2092510c83d08762172509c2ff060220521e9cefb07a6210c21d8ce510cd0f4e17f830307a610ec240874710390f4e1e98ce51361284622581349363120441343d3898a12cc17f830519ca21042d58c2907a6284450981111361287e16887ca94370c0418183051b4210946c549d785fe0c0424f89d694270bfc18183051b460df46bd4a1185fe0c041fe83ff084a35721e9c2ff060a0f4c5de83ff1785283e6b084251ab1283603d833e93f717ec33a86208e970604336470b875e1d2c3858a7c939b050c15a401d803a0dbc5064819898a12cc2d947c7898a12cc26084bb06020c0c6638cbb19a20ebc3e383c10caa385c3e948158a260cf2409c51906f614e2407c2ff06060c146b184091b39203671b830e9017196c32885f090130bfc1828c011b0230bc2058dce900f196c31c47f58fe2257c426476d8eda204a3e0c3010606439a3b6c76d1df620623b6c76d10251e8e24088dc8edb127c4a2880b100e278c407830106060c1440a852d1b3620248bd90e7101a1e8c1ee83d11b6919ce18083030d6d14be4e681f3139a1f045078819102a0f244048303060a19cc793880f1422201c29783031b3519ce3e08819102a19cc2a187f50596284440383cb208e3a243b6880f0ef2265c23289fa94230bfc18180ab0749283e4e6830317a2203c3e083c9101207cc40a83a9100e14c46cd43a985fe0c0c05584850751283601480ae940b0bfc18183a493ff09a40d749fd8fda257c4244429860610a24fdc52f0c4527e642e867710b127d61e68830939b2734403802905fe007418180af0e8d27364fa89cc93ef1a0c8a749f59e82204a4f1c477132d27761808305149127364e689db85fe0c044ebc3b906790f262ac83c8939b339440943c986020c0c06483c8938f37442058c3093430e844124997828a3b824c2c46d08ce21524bbc2cb0f9502ce05983a385fe0c0c1d182ff06060de440e46b78a9a0f02059c83d0fbe050c3fd80b3015620743e5880b05fe0c0c161842a81671f7c04c81430ff605f43d2880b01660c041818efb1e620f0c421883f10560b1435b40b386020c0c05980b513091f7e4bb89870fbd263e0648df0930f04440b447e98fd2257c41b4985905637c43eb497792ee210c4c282d30f952616262821f096625dc2d98ee1107a25147c287e51a7525de10f84c50966))) (q (q (ReplayFast.packedGroup 6 0x10a40cd87d11022053c213885f0cfe454c22c414f8dde1ab437586d5053e0f2408181970a9e06640f88183085220bc1e68823029e204441d8483019e119c09987d1032e03f4088815d0fc20b3414491090472144c2c9885a88cf10a40cb8199053e040c2a781f1030620ec26384b508ce144c42d813302221f842d885931755120e408818f0fa202c406880990905053e081829f032e0664214854f03e220ec0328811031e1f44058819b029e026406886ab0dda109c42f867f12d611663fe914d0cf2453c42d44278cea45420a7c0651022063c3e8817d0162109c42f814f0cea454478480d0884f12141af833b0755053e408818f0fa2131c015819910be19d41689151228a1ba43bc814f084e075c631847b20aa05844278c5f17d210344fd414f90be11942348167109e04440a782dc884f19d43118f2f0ffa053c427435f8cfe15a2081c4290916109c08181991bca44c43e8410388520a7c245842706be116442b83c9105e150c15f84c3004e0da440884c10fa209ec0814459891610a441144278852208c214885708520a7c1e4914286bf0a7c26183c9004e122c1b484b5032e006c0ff835f2202037422c842686bf122c261829f0792009c1b481ff098202f41af865d0caa10a425e8e590c7239cc66b44c1832e440c26080dd06761d1c21344c199aa065c64281b51889035e05a80d6897710a43d344b398e232141118bf28917122c0ff423984721f82246c19b033241a2245c0ab053e02f47fc80de88530a7c214846a8907066405944818f7e205c16587f288d7127c0ff4467832e113e8918b5e885302f418a835e884f066489887c2879303242ac835e853f07dc24f87d8829f053c14f43b98aa607c21dac01d021e3c847c380a301bd0ea631386410c490e8e10982bc80ef007406e8076800f15bc003859886fb00e426b86ce86430ae415a85251d890c160f181f6860712947f243019dce231a17fc03901ca24a418742f38cea400417742e5803a182c307850685bf1394179429f8336066430882bc824b032405f81f4820714c408141158d063ef200ec1151426007208acff9053d02ce5dc8b7c80531a0c0fd401d803a00a41d481248053275c08a87ff024a007424280b313ae14b4190802909820b647568143039a14bc3d4876f130e1f8c0bbc5930516348a059c125022a1fec16c80b2803b275c00e417587ba109c0ba8e9c824b275c0bb8125098a12cc2d582ff06060c1400e82df1ae236dc201840b1b8a1b6433d42df93ae05dc1be852c803b007441241798b1a16247474125824a05de4eb883c824b05e409284c5096616ac1808303060a05dc16f82e5093a19541e083a3075e363c2018d928747007446e881a85cb00740bb82ff0606268216fc177022a14b42c782e5100905de29681770746120416f837d8b1e218216fc4c5096616ac18282df0642373a16fc177074612040bc8125098a12cc2d5840b076a0df41ee82de876b0bfc1808303075e1b6460c43a3898a12cc2d5801d0a5a20a4410858f07460f741da43a386420c146e74177803a0454181830502ed0b7e16f830106060c148bd884886fb0074410848110a10b960a187e505aa261a0bcc32105fe0c146b984c5096616ac0bc832105fe36020bcc1150a5a0c0c182858f100a3c9c42a83dd0c9d05de23d8f270ff10496190880f098a12cc2d583210606369a00ec01d093e04941728715098a12cc2d5817706de045429682ff06060c143ff8f27090e21840bc858f06e2361a172c01d02ee19cc08a82e50ffe3ab43238029098207cc0e642df93ba20b20bcc2ff06060c146b28d9f081236aa0bbc1770606330a0bbc2df13c60b7c00e8673024a14b426284b306fa16ac1d1858f02ee3cc417f830502be25020bbc2ff02f205da1d1c855069620d21bec2df05cb120c798801c85bf045418183051436007433982de85c316e414285dc85bf21441a58830803b0074214417986fa35c20bbc2ff060a12ea00ec01d01ba0c0417f83b9068104960928843022a1fec0a182d90fbe120c41e41258eda0c1418181150ff63c9c41c85630a5a19c4227812502ee19cc41581790f4a0f3405a8f2b0f9505e616f867310560c141818f27107211ac2fd848b03e61f5c2a3874d0f16287c7b0417785fe0c0c214816302ee1f2c1688d311a820dc469c4177907e11ac2fd848b06020c0c29787d705ca15143a881770ed620ac1e890e70f49049626284b30c2a16ac1828303022a1fec793883908d602cc0bc82d50fc904561d18115024a113c08a83a3024a119c2b1852d0ce2278c41c846b05c20f2424682ff0f960b2c698448d85fe0c0c0b1874687930bfc6c242e193c620e423585fd05c23c8c39c878b12ee3d82170c9e31072122c2fe82e106e20d2c41583c90ce61f5c41f85450ed5119e092883c889f14cc3e5417985fe0c0c0bc43d39b623b746b483831785049608a83a308da14b42c784c50966113c2d582ff060604940bccdab1b0e0dec6ee4125822a1314259844f0b560c84214815f1011045629683a3098a12cc22785ab06420c04182812513c605e440e88210b1e04544af881f07ba373a08ac179103a0e8c092852d0642278c41087e70b7204541dac9dd103d05e63d1812582f2265c0924179904a11ec092c9dd076a0e8c2968321107a21242dd88510fda045608a812502f1) (ReplayFast.packedGroup 6 0x1efc22484690f82251c4c090131ba91efe248849313351ef63dd8465030205a47ff8b2c8f771e94232818102d23ffc1c98f8b09221eec57487c30f7a244c3df89f28f8712442498919140e0b444cd47bd8922125c23489df123e223c1e78a0b0f7a2c6c1d78b0d0726119433386570ad20cd41d047bda0262b340ea8b408f77124424a8493092e1eec4e989ed139d1eee3d2818108ca0e4c7c587af02d6029c24884930f7627ac44184490ea21f043de86170c362bb23e0c49112262b943dfc2d113211eee3d78491092611a41fd8405110e0f3c50187bd0f760ebc1c984650cce195c2b483a1066a2c423dec4650cce124c24b836d13ee2a5c52b47bb95ca187459447af892212542498a01140e0f744f947a588ca197c32b863a8727119432f8657072618dc3d24393892612543b9849109260e4c4dc890b0f5e1ed651587ab20262aec0eb8a7a8f5f124424983931372125c73287ab9536112455347a980960d4a3d3c49509263ffc803877308c51e961c98491092626e44e0846913551e8e00a8fe88f3315b42b7876f95f6401c56a439387261dbc1c5837f16311dbe594837316650e4e24984971cca40341c98b07072e28ba1c9c391072629123b6c49d11051cb614a85c30af617d42768f171bdd05d63ca86e50f221cb40ba476b812235b23a8c3cf13dd167e2d3859f09111d3649d8bc91eb51d2e26b841b0722185c34787868867087410c82431fed048610e821904763fda082c105024210ca397c4d90bd240ea38ace471e4d0e8e328867f07451816302908a8e17075c67946f180361eaa36fc01b0f651b6626081328d9f11ec0a28e968d9713642d9405b80be016a364c5110a161222363c60d02cd19ee10d8c6a8cef067475e84ed021119ce651822b18d9031e063802c8c9f0a447a7464782f605942e2c0a301521302218c3cf10d504162188f5b0b8a0862006c39b17b612bc6ef400180020034082464180361eba313c4bd09da13ac031802c8a0b198c32a85ee876b042c1da4503814a037a250c5050942140a312c03100d9007600e884682e700740b94623803a45a2308c01d13b1053600e814c86b700741ad460f803a3982306c01d1e7d0ede00e83b68bff00748a545f9803a35da2eec01d1e510f7e00e83de8a0f007428345bb803a376a2ccc01d223d163600e91048b1300745134097803a025a2c2c01d2199154600e85508ac700742c24557803a3e1a2a3c01d1efd151600e8f208a8700747284541803a155a298c01d1ead14be00e8dfa8a5b00746f144f3803a3b92264c01d1cf9131e00e8d5e898b00746fb44c1803a25a2246c01d1bf100b600e802c891300742644483a02e2eaa240c8cf13ed11de2a689f6884f2e442138c4c88b3135434c401b81aa07740fa801b03ed10a65c8842783ae30da0edc0e30ade1d3a00dc07b003505fe5d38c6503ae33ba05bc17f0e95006e0ed801b016e065c0cc913a8793135438543a3a0da00aa0a4c147074503ae27980ea80e704640394071829201c21a6c5bd1e3d0a7e076834c8093012454f41df803a077406a8cf6837f19d4859414f818e43c205bc49f03b613e400d829f005603540cd819710be20440a786eb0dce1afc3648427105e077c05b81bf033e1ff43f5848d05aa196c3f0827905120f246954427a0de0ce473841db80360a7c015809902c602ac798882310be14cc0ed86c70dda20440a7c02b057e19d40a741db80560afc0ed401b803a00ac26384b5098612f400d87d11e823cc482d87c302c61c04214429f81aa0a7c8698427037e1f42213d0d3033625ac3fe42ed89aa14d214fc0d503ba07d40cd896b00560b6c86988e70fc200ac15f80d50ffa2044417828903be1b2c36486df0dce053c17686411de500ae06a819908ee00ac14f8458805712ec24080ab08ee066c0cc802b1dd6109a240c19b033200ac775848110021fdc23b87bd0a623282240c19b033200ac77590d30ff911de0cd819900563bac77d845908ee0b0c3fe447780563bec40844679a0e18345d6445980563bec3e8442992e61d1a213d1450f7900ae2418427005603540ee81990852119c6b385330fee02ac0fa442980561164214446799421166213802b0336066416889cd0901109e015819b0332205c21382c3139a200a213c02b01aa1ee4233819f0fde1164213880286970b0413e8488805700ac06a81dd03ee3d043e8402b88ee00ac1a480d503ba12ec0fb87c30f9e1b5c1a587c4897703540ee81f488ef1efc01584830faa1ef43e182c5192e0dcc1ba8d5108ee1f42015c7d109061efc3ea87bd058a066c0cb80d50f5612ec0cf87bb0c861f340ee81f7003a131c01584b5098612f43438f411e1e1f241fb89730f9e0f7469a44bb803a03540ee84c7096a130c0cb84bd19ea07dc7a0905b12e5122e08d8278829f066c0cb82ef04f6053c3d94483833606644e64467832e30f222cc19b032e066415b82b50cb64292214c0d5084f066414fc1bf18a9053e1418ee30fd5040e5d98c8881ab035421487b281ab10a414f819b032e0664081854f03e202c40be8183029e11643e88811031e035435586ed084e217c8a987fd05860bb413d828304e21faa06ac19901aa02648984459853e040c0f984ba829f0a7c08181f30852053c3d343c980ca06ea11cc2db130d053e0cb8199053e040c2a781f102fa)) (q (ReplayFast.packedGroup 6 0x62e52d875d1ec90426009853d1612195c24886650212299455a410995ee061c19c8109002614f458486570cca2b842f885d7205504260098b0915e214f402783af15ea2c1c2698301145e404c565807f0a36064c0c38491092a04bc529803513ca2bc40c5801316121e64212831b063a42243b7404f8922125c4e4401395220e4c5588ffd030e125c19b803f1f6213741f0831706de0cec55a810920060f8c0c8847105f600d4397872d16222d3c58f8b2f009e1464266855f01020ebc00989ca8e5f061c0328a1d16362cb45a0870590660ebc43e87048e5b061c19b8a95030e0e4c558833b1ffa0cdc7d8803f09ba0c5c55a900308e20bec01a810900da1e9438486b91fe511c624a8497147a29145198a35147240c45184187830e09ec23846fb89aa2aea34ec0cf07121a62180c3931562124c24b9020830f2aac50c8a8506021a740c3811102651a76036816f0d3a01b424884950d6b10ec4a5469d80da12444a3466b867e13ac28a465f89621452180c5d10d6a17a4180453d9f9214f45848a7107fa3ffc5a2453d9f9210541ff8f9714a50c06036839315622b043d0901f149a3ffc55383ff1cd22a4480c865e8443135c3d44181830205920c5c2f705f22bc2036c53d07262ac40c3806d02c204ca036c221025e29343d38aa7155601b419c818b084a2a520c5c7a7154e1004598406d8cae01b433285ed156a2b0455585d300da1e9c5538ac1081a40aa036c53d0442087c1c98ab11ffa18d4180866b03161cbc55a810907c62a9c5558a91081600e4268830f0dea1bfc37b868b0d421a343d28a9500da406c2568aa12076174427e83dd8abe2aea036c3dd00da28620c5c18b150119ae29e8393156218d40c5821f09ba16cc2bc8a8086030c0429ec2210a7a1bec555818b150219ac34e87a7154e042455a872d0802124424a90230ecd1cb655d84cd154e2aac20083e315221cb401c830f20361bdc256868d20ba2a842e8855f09f91cb65538a9515762a443d284d50072203237dc66b0d6b407c34e466b8a7a08840c585e909b24174540453d95822a2c29e856d044208cc52686b51522135c204866b156a2aac09785d314323ae455d86fb0c32402a335c53d0d6a2a441198a4d03162a041108aab0e921bd4345872d14ea13b41308ec10cd51d261108eb91cf51cb6555853d0cd60ce43d28a948cd7286429e86b5152200cc2048233149a1e9c1c98ab1092212540af8a2b15563ae437f86a10cd61f144f246b584662934110839315624064515812f15560bec1ff865e8a7b1e9c5534463a00e2b7a18cc025039d08861108a848317088410f84630452089c5608a850d3a13641c98ab11ffa062c5268aa7025e286435a835306322a8419f900f0a7a2a6c515887b0cbd1ad61008665030e067413c85e905311a761c98ab1149a0bec0af8a2a88c7080439690370442118c542467788021c92231c72d01c603f410081950cee2ad42318ffd02122aac553857108021c943a48a1907ba00c402586250d3a1ad408047499ffa2a9c20082fd07c61d9c548803909a20c3c37a87490ec62aea33bc0fd04020e4c33b8ab08e5b2a2c180c301149919de8aa84628cd7012c03480cf1541197e50c8a2b07262ac40c584971f720e6419a8aa101be2a6c54a80cf10f10c061c9816115610aee18088d284431efc13d81870cca08840ce82770f8108863df827b030e042426c81350f7e09ec1c98ab10cd6197c0c38657030219941108161219209d413b857912ba409c33b84890e5a071415d47c5954e10941a947bf8f7e0e4c5588ac1045e22223e0c22102691efe560823114991ed68b68ea484430e4c558800902c22a041108a8a8f5308ac77c406d806201b471f87a884bb2a9c7ed8a4c800f097400347ab89d60cca392c4250f4a1c947cc464980721922185c039020f041c745830a8f4b1094720478f94ea2aec54a8a9114562a9c555878f084a29a23d0c56d0ade1d463a88aa68ec7146428d8a9b202629ea3a8d00715011d0e2b787a0891f123c7114475851e25b2238c187026d0fc63a889c887bb06dc50c439387ba1efc55d8ac10c2e0e4a1eec7ab0f6a11940c083dd02ce3ff41f88407083a2c6c5378afa87e30fc41c9c7ab072611940c083dd02ce02ac04c87a5057e0dbc24884971106272423a874313221d8c2388a9b15762a8c537851705da2a421f8c46503020f740b387ab07e218542b990348f571f041a483f108ca197c32b84910926251c4f584490f561e9c5a28a150c6e1f0e30b89f28f831ed4203902f0f7f40b43da47ab86923ff43d547b587ba29321f8c7b50f4a08ec148839308ca06041ee8167015612ec05680a70db21e9416a818707e203ec3dec07500590fc6333818b092a124c1f883f3097212fc01081af207e07c40fa47bb8ad615b42b78ebf15b11ed61ee818702691ebe06f81fe87bb12443d787a502ba3ffc24989eb0f6a0f723d7cfff1d850f763d284910f5e40a423483dd0f760b6c48f43dd8f5e40a423484650cbe195c248891f07ba18dc7fe8a6108262ce23ddc7af0f4a124407e815d1ffe0f74472890114720bec3dd8ae3051222723ddc491092a245c3dd891d0bd22d142088b388f7710ec59c47af8922244a3d2c7bb0f7a0f743d28ae687bb124424a8493122e24641ee89128f4b1e943de87af0cbe124416982d10596) (ReplayFast.packedGroup 6 0x16d2339c2eb098219ca3f9c08d019517563f985d51aaa175c6a545d58baa17646a747f39a1e34342e98d08840f14fc3a3407d80fa081a190c089064207223f8c02b0cfe0f7c31c47ef89ea27fa0d8c08b06d212dc731819d14e6041c26281b08fdb19f431c47eb835e183426281068fd305f40b445ef8cb619442f747e782b2041a253c4a709fd187630e8bf28fcb0ebc3f1ca9d0fc324541eb47df89820d223eec4d719e51f6e26b8f4719e51f6664a83af1925134626889388faf04b423147d5825a041a3e9c04b09c63f8a118c23119451f4623180ae8f9f183408347cd81da00b23e5c0db020d1f2626e89308f8f2ea42668ba68f8b050c0b347c182fa060c07d47bf898e18da3ddc6230f311ea6260813485030a044b342e385c63eaa30ec23119b1186e30e861b1b951e9e049808f07911e861a982188f33148c1b6479799ae334c30e8c968f1f0b9c172810885c73c44171478d884a03942b68fc30f491dbe5ce8cbf03ae31623b5c14b0ecf051c01647638be216f410c46578252014c32b47518aae037a3a4c1330c8e058c695472f85d2046c083472d9fee43d237dc10d0226077a339c0bd020d19b63398bee8ccf0a4487946659da60e9232bc4bb08c6151230fc1df03e117e60f185968bef017402c81068b1703e42c18a768a87133c6fe405380a6014417b453d8796244221bc4371be63c32298c0c91ce914ae048810680b722ac450816f050a228a008c01100b51406008876a8993004485644ab80221e5a24bc01112a51256008852a803b004400e426b802209aa221c01108850f9600883e488ff004423f432980220ca2249c0111a6d1246008904a88e300442fc44638022437a1f1c011135d0f860089156836300440d843dd80223dea1e4c0111c490e4e00890508713004482f438180223a421b2c0110bed0d4e0088f34869300447b6431f8022150a18ec0111ee50c6e00885308603004479b42fb80223a0a17bc0111c590a4e008878c84bb004475e4205802239e20c6c0110991062e0088e1a830f00447254181802239320bcc0111c3103a600880e88213004433641078022063204fc671216101b682c8134809f0ebc026916707ad00460c38011060e2a84036804f013200dc17d83391576293454a8fff0792027c7428a9b0f1e1bd48098f1b0d82187c53d404f809e027e036801120720ff4555404f9456004437d830100da2a84008809f156a29341f18fff009e2a6c18486f50d16041c1a983af063e1f1455541078022027c55a806d009e0c2437b868d07c629340c38aab0a02162a04fc18706720c045508011013e01540278a9515360c241d786f51c1e3f2c06c8a7a813f061c19c8a75152a0c045508011009e2a6c1848e37106501b603680110072027c072840b02120604083410980222a84084838706e22ca2084c06d002200e404f80e50816041a04fc18b030e05e419c801100722a84183806d04ba0a4c26a8e850dea383c04f82051ffa2c3458d83af0a320d4400781091f923b5a102c09f002200e455082931d0a1bd40c5825d16562d141028462813f004401c8aa105263a1437c87610dfe1a9c37a86c109aa062c12e8349060240bc5688a4700fe38bc0eb81c10aba38f404f429383160bdc5ae420581c62a840c5818702f20ce458b83af00da1a2c3668e0f10660644564829304090bde7fe8b40832312a425381908527096c758425d954200441c3837103022d747fe8b1a83170044110818a83230d44005832283171d4400884d7031505e60088039156a013c1c086f90ec205e48098301002213445508a7b14562aec2af8e2e831701b488a41799536004401c8ab5009e0e0437c87610dee1a3437f86b909a20f8c07e830705ee01b414984fd03160d4c0c88abb0ec614d40bc8aab15823f247fe825c85272a841ee8ab483172a840088039156a013c1c086ff0d721bd434583e300da3b241d78001064506060088aa107120e1c1808a4482132d447fe8b38809f2a8400883871575004e7b789be80232aac08481870676013c00883ff0026195c3328ab50bda174c8154011809e06040848393156200441cc8187066e004c3338657092a125c58b8b5d165610941d7833b156a15a42af89d0809f06040848393156200441cc8187066e004c0c58b1716562d141d78fff009e3b24538418b8212004c0c386570cca2a9c7ff833b156a29342f685d3083240aa0c0c10907262ac4008839900262cd45998b19165e134c28c818b03022cb20c5c01302122cd40c38337161610941ff829300262cd432b84950cca13e42e985ed13d106060c3833716160be40368fff200e29743dd8ad7165e0cec0ca8ab507c612ac7d940118212061c19b80130cae1254332833b156a17b40c5831b166a2c2c5998181165a174c2678425002226da0c0c109030e0cec32b80130cca17b40368ab503160c6c59a85d302de0e4c558849109263ffc80c848705b6060218dc18b0212061c19d8657002619942f68ab50922125c18d855f16ba174c89689be8637062c08481870676195c00986650bda199c2b48ab5066e124424b8a090ba62c5c5ae89a5165629bc80a8f0b084a2d120c5c109030e0cec55a83e30cce195c2b483370026124c24b8b2316a22c4459c8b4f165e0be42b6855f134a2c7c8098a6f06ca2b3c51e851703ae062a084c10915fd))))) (q (q (q (ReplayFast.packedGroup 6 0xb7e27087548413075c0178c6503b71334833400390e234ac06681990b2e0b7c001835104ea3bb406f881f008a023405d8c4b0b0a016a001c1db0f8e2e845ce8b9f16be2e9c001820883b70c9c0ed43518546110a16fcc8517622e5c1a88c80853745145d481d383a6319a0edc1d9192500d617c8cd519862fcc6388cd9099a138428c8081006a15bc07181db05be0a6c622844304ce3eea1a8c85b19050c9e0ec8c97192a0c261c7885a84d70e1c22c42098372419a0c4c00f031106c625684b90b55062603d8340830f20e42dd417b819a2dd45b88b7310660c22007c513001d01ae20a911280bb105483c400f893e1b7c2e6806b01160174007833916fa07cc5e48c4d00960cd465980330ace159406d8ce7156e335c06681b102f60dbc1c28ceb08ae11541958381030e01a408d86a1109e1bfc1f08eb919e505ee19c8b7d0066159c2b28ab70aba03343a6869900d2135c34d8cf30e3606241eb817b075a14720d8c0db156e0ce4193832f0a3a05ec0c3406b80ba003c19c8b7d03e62f24626804b066a32cc66b855d019a332c035801b001e0ce402e81f3179203342ae8cd7066a32cc2b2856716fa31340258ccb00d644d41b886d7156e14240d88333002a007c36c874d0d32092c3ee41b1801e0ce402e85cd01b62adc7c781511c0901ae1b88b7d006601ac34d871b07b1064600d87b0801f01742e6855d019a41bc06e80db03e6335c55b8b7d197e01341b381971d5e2f3c00a85f7001e332c05581b0801f003c1b9815919d5003e1d7825b156e0f5c38b868b0d9a383c19181911f96129463383511f3a09ac007829b041231e21b3c05d0b9a037455b8cd720de143c284848d06de1bcc665808b0e8a2f6c1b38381097e130c1bd8043067d1bce1b7850f06e23ea4659448d80ba17346268cbf156e335c837850f0a12157406688331996022c24680430736127c3a28bdb06ce1b7c1c084bf06f5123643c85cc86f70dec0a287ca81d70ebc1eb870d1f950176075819d14e617340f98f1b179e017424687ca8a5f31740ea8c96891b17340a88e9881d7143c2e680eb00861234075833520de173400686f30b9a142428780eb00860cec19a83fd093e157406687190f061b7c297485f989232ec0418cc68f0707544328c950106324a297c52f0b991c6638c8c368de71734284850f01d6010c19d833507fa127c62e81d5192e1b7c297c0a302ae05740b1852e8c170dd4419448d86de1c021fec5670aca07cc0cc8fa701123b147ce84bf0c160dec3e590e50ecd0dee24683fc81d717341bd80eb0de60e2c1c38caf18ae07540b18c9088af115c28e46f381d61bcc3c18c5703aa324424f86df10bd115e045839d08ae0d9a42fc5cd00ca028c054815d0db11e0e066855d06f61e0c379471998b620cc62c46f386f6173438c83870de51c6606e8b6e8de71734075837b0aba033406e8b6703aa2db45bc87190de605745b1451d8116143c28487bb0a390ff6262884e861303745b240eb86f607cc2cb892706f617347d381f31f3a165c42f86d71d8a149418483fd0702050c075478389aa1c643c143fd83e6165c2ae80cd07fa329461f8833194d0ff688c80cd08b10c260f985970dae3b1429284bf1f3a3e9c2ae80cd16de2d945b984d5070220cc5b880eb16f20ff418487198dee1c641ec43fd87fa426c5bb483390660ebc3f0437b8b9a03341bd80dd16ea32a462e81d5192e219c1c8816319a521e606e833e90cf3114025845886f707cc2e680cd0b2e03746548c4516ea330c26a804b06f61a6228ec38101d71f2c00880ea810714740414865986e075461e486389aa106c30b91488107020c1d78fdf1065217e06e85cd8a2617323edc4c1005a03a409a474d8d321d3426b83e119e51d363ed86988b9b217c03d8d2b0ace07cc24f912f10c204dc06f8133052202e405d85090a1e049c15d801b0a89049e2e6874d0302049a214d139016606cc214913490c334ac09b80df02660a6405c80bb021a044c123802b0059217e03d80df017634ac04681990a8a04ca42cc85919ae2ea41bb8cca90b321641ba838f173d2176292810890b70ebc53e870d07ad216666b8ba10706330a42bcbb11ee921560cc812b01d201140838063012200b2429c1b902fd21465d381d718c9193602d816f051e1932427c4e90b9d213633f863890930f841a98256908f160412847558eaa01ba422c1830269210e29d813290830244842448f8842123a294c529091120fe04881ce907b055c05483930fd520ee40e81489073010409c483789ae43e467948358ffe30ca418c1130b0920be33186550be1182e17381090302182a308c5290c2120b66818fcb1b5d183e051860e90570044199482987c63ada413c3591c25209649b85911339208e0a482dc9043066c016481f8bee06a240ec65b054e09e240dc623021119ce0ee80d502ae02a4339481984ba06ba40bc2690211041672381048c17182c24442818502267240ac46913351fe60e784b70ff120462289010901f102c2108be0901b0f8c404c31d1d6d10265c38b8f08122e2a402cc151835200e5c38b8d06f62e22400c421083e35f23ffc4170832104c6c346238b96171c24442a983ba035417581c30552130408344618c46053423045238a4604223fec7110be51fee0e284888ff312fc2e747f78bc2179c08447f586a6) (q (ReplayFast.packedGroup 6 0x4ac089810d08c600b419782939226247421d891680df3e3c489879b07c201bc244884f05250e4e695887101be04cc00880b906f7044c086802c86db01ec1b6437780f6144c1b6c18903e60d145e491088313000c0c4835084f3144c240418984f201ec1b680030de20624895436d94e6285c541436780060d4624f889c865b445c481828311e50c9e7378b80862312b438042df8d0615a42a4854b0b3e141212eca7304b909e600186f100f609ac0ae8153076a04ac72f8392830312dc25f85cf030109ae09987490b8a4162123c5691cb6415a104c6830aca178c3c740eb868a03ac09941db88d224620e9c1ad003e1eea0c8c32d065e11820c4c1570b8a1f2a06ec8711cbe39c4415406f87c216aa02fc54f227d016e1738106801f22ac3264003801e05ec02d80dd000600ac0378043014613043e581510265000e007817b00b603740f980031792017c88d806f0086028c0ab81630f963cc43d984c080df003c02d80dd068d017e02d80dd03120644007805b0006017c36e85690cfe01ba0c8c00f02f6016c06d81571c0906260ae813282f71964334856882470aec64d40eb80be0474199406f8b8a006c3dc80ab0a66064202dc07b001e016c34185691cb6174407581f300062f242ae80cd1a5601bc88d8cef016612843ac869f0246012c6264123a2c62ea2037c5490332436c00f84ef068e06244b7405b824603ac00781a303e6000c5e4855d019a33bc03d8d2b1cbe21c488d80b31ce2037c008806f01721a843ad805b02f60ccc36e84df0ad213fc328867f0f8e0b7c0e9914482f7003c0f98003179201ec4388e5f034634ac1a3813310c2011413c819b07c9016e7219139026205ec418805a8347194c7e740eb801e07cc0018bc90aba0334075807b024643fc5dc88510346174425089250eb1068e4388d2b0a9a19a4331800f03e6000c5e480df002202e427783471d4204cc43080ef008a2084321418989ba10d2091c07b03e603ac2a489c501bd03ae00780030ad21964341807b1a5621c400888610266199c1d183b481cf34ac14c813306ce037a01ac4b70665000e01a8cbf001e039c06e8035000615a40f990c70a9219a4837855d019a06240ed8c6716fa33bc2708cd719960ebc0758373153a33ac34581591f621d4c67984cf09fe082488d4035801e000c2b481f301ce431c06d854b0cd200d40d1819709e24434091801f18b2075441e8c928347003c0738035197a133406e8b710aba033462084e3048d00d600780e701ba000c2b481f3218e036c2a585490cd241bc2ae80cd006a065c278910d0246007c0c4883d064d00d606681a3099a13841a081db006a091c62283511885091e0db87548347431c0668b7b19aa068c0ed82471991076e1cd8bda83472dec0268cd5019a09ac65840e783b632fc007807b03b621c469580030ad219a40f9855d019a039c1c9910c81cf0be488d8cef06da02cc0268ba9189a319c017916307ae2d6434b84cf08461aec1888cf3034603847ee825b19be039c0728c7900122fea1b6c59719ae2ea4665837706d9076e03d800f000615a40f9855d019a076c3b790db003e443465e8b9d099a2dc41bd8c4083b7003c0f980030ad201ec438866903b608262fb910c83b70be42ae800f03e601ec06683ad0b2e02cc898885121fe13840ed8fe704122e446f0875317261a2c35d8a5b1f36068c2b5842304b63aec5d1856d0ae22eac0048b94875b0eb45c88ba10c162e7a1d6c45708aa110c8808351009d0dee01783d686db31344198cca8007003c00180dd06890c9e00683230c7e091c297432396ce07545b6424786ea03ac1d787e318c905ee320801b0f6e432414287ac806b2dcc5ba837502f5000e341867f0cb21944837800f03e61574066807b1a5621c40018035048e33bc3b7913101662ea463381d3005e0eb46508ccb0726037c05c837b05be419c88d8261064e06b216fc4cb099e33cc124903b20d5091e65f8597019a33bc5d48cd716fa332c270804d06ee0ebc3f08322806b000c03d88711a56003c0f9906f0ca2196433f86830aba033401a876f226202cc6b382f90726037c1b687c717262e9c0c9851b09c2123412d82df21fe098415e8b9505ba087c1238249170a2eac5a4856f0da1123605988710cb2003c0f9855d019a207c89d875486db033405c8d6703ae08241c790ff10b6207c0d68c5b04c20c9e25b836d057a1c0c16e82470d9d00d64388659019a00d45ce8cbd16e2133401783d7064e31021ebc1b70fa50c9e1eb881e806b165c4388d2b0cb2033401a8327173e2d7c5d08ba706a30dd43f243278b2e196432980cd06a20c9a22bc44308aa00bc0ed445599aa0c24664444396e60c245ba435186a209e41ebc72f1bce02347db40358b2e21c40668299103e00d442c9101009e216c4198b90809f44745b94035819a00d43e38b9116be2e9c2728754806b087c2cb8d2b019a0c9c1a882470492378401a838f10b62dcc6218cc9099a1f4a001c07b1a56003c0f986530cfe1a0c2ae80cd000632340278cef0ede02cc429837b04ea2ea40e9802f1942419c26584cf19e6090c81d43ad86ee03aa1bdc68310c10d9e08680450aad013e0668c8d0b2e335c65f8ccb19de2ea45be8377005e06e4027400380f6062400781f30ca61964341855d019a000c3b780b32272214c10487c7174e) (ReplayFast.packedGroup 6 0x1c0668f1300ba23bc3a3853f0d321bc4364882f0b3a39ca02ec05d064d033609b811d017a13ac0c3405d972e0e5448540078a2607d428881ff017a142c89a81371bde033402e86f106461954003405d827207d40ff80bd026e07dc18f86f300ba001c33e82dd021e0aa2003c117023a001a035c137023a03742808186803b04e40fa81f70226136c00e81ff09ce04dc05e8d2b063e1bc200ec1390226011419a84db03ea006c0fb855d0a12159c2b2801d03060474260806b03e20e4c04a831f09120f8c37f8287048206cc7818b7e8483313c1ff8c46822700740c1811d022604e40ff81f500360334277800e8227090400e8183027207d400d81f70aca44d40f8910321f20c7c0894241803a060c09c81f5003607dc26c866b00d7136428485670aca01aa00ec1f500360072089c225001e2564089810d115a1da40164225864e2e5c61d869d16d501ae1f0848903a60dec2d840078272456c00d85d103ee44d402e815d0852079c0c688290f4243e40358b6f16fe2d945b48b83000d01ae0d9806b189e089461c405d83ee093402e882f063e07c20e9c1c703e1001e1128006819b0c9c89a80cd22060e1c5b58459009630ea02ec42903a6090402e44ef906213ae19f84eb066613bc1e2809503e11af61c4848881bb037419f41a183423efc35e809b0df915662ac87188d371a6c6734719819207c238bcf3309111c360f181f4816702cc89c470b83e207d234ec04b0d391bfe5cb9103226a0e3c5b58c831902033c42d445383c6114a191c86503660c8a02ec05d0bae44945bf42738c4609ca379c29b060a074e89a81d303b22d7c0d98b908de307d40ff80bd03e1017610f830500d62d7c5b78b7f16d200dc02e406b836639bc61c806b189d1b765d5870b18d11b5e0ea8c528d3307d434c81fe8da3136428a418b8a4214940c543eb87d63232367c0f104391b365e4833e8323064476543eb87d631f234fc1e721b51a6e63081d519351a6605e83b88167214c059418d8bca177c0c683e10d951a5e34181fe8d2b326c1178ce88ce703c410d45518aa20f02336c2b70572070c3b342eb9ece07f20fbc2eb03eb07dc0fa440f881e133a334cea90789190609090f4871b339c3208ba486631e7c198838c8ccf0f446dd465f8e7621ca1c6c38d1b0a0e3c5df465987fe10645fa464d8a26182a150c2a10dcd191e66d8bf7081a33a2320c1d9193518fe66b8ba103b2325a14dcd6705350aae15582dc8c3b07fc308c6dd0ad1182e0fa8edb03fd07de00181f6854b098c15281068c1332d465683ff195517b64aa866c87ab42341ea44ef8ab213ba2eec50d078917364b084ee8b97056c083442382ae041a1aec35d179103c607884228b933144634455b900620141c18395181103d683184bf0b91016e874857901ea03c402d821687ab32a41ea8ba08a47156c1f0451f8a3e148a2c4c73d193d0f761ee88188ae315c42cb42e985d2206a2c2c5cb1e2d15c67b3853e8aaf21d44d183cf1379152e32d86510bd915261d288110755151e25c865e8a6f0fd4127443191a210c446144438c46110a294c77d1c023ed2205c6830f1d05de21d817682eb11a40ba42ff88160bfa1adc02b06b5147620c88008a0b028c33942e18cf20b82219c5790865140e01586468a0302e4281437d88420df20bdc58102f513c62bc904280e31824038425d88a20e64257836b004a12c41fb419d833a0972217c40d085d03de07b916489bf43242a344a580561622103c36f040d0dc61b8838712090dc668d83711a41103e20784a4899f133c3ff8774899f35f46c0841f181d11d6630885f19a10d4600184bb06a10a1e23a8963050e264a265c08d0a01130e1488e42894b105441a448d8c3a3212236c22918e911864cf898b08da264222bc45708c20a2c1b688c088c322dc146898c88af22941b6893288ab20944cf42f18ce20bc2221d0c90bb90a864dc82a112fd10d671485368857232445788b8884703d408343fd96863ce471943e58056155a0a5c0250296293a1dac10d0269097e45888d5114e234c12f88b4875b083c15a43a3a0a6326a1c9c4bf0a4a213c084435189e614a2167c3b7109909ae1db820483e723d434a41ad8a9e13c20c4c28d06da240a0bdc2a7042d01de2fb81ac801b143c244400380060d4424f80031202003400186f103e60b3c0bd85650ace01dc13583df057e213446c818906ef0f847a3426b801a000c03b826a86db0a24147816e80ef000c00682bf0de201dc088864702650b3e289817a84d7247c16788e482f707cc03d83451792312c03d80030de209ac09583b5017605ec17b80de86cf181c42642c58b3a168c2798568833f0b1447c418985d229cc0cf88f0801b0d9c001800d06ee01ec0c48def06590626006818918f9074e5b681b31879049e63e8c9f03722db2037cc7d187a06d464f400d80f6062400186f103e60db4287850900de41bc006819d1d5e2f3c5398269002a02ec1c081d3093e1cbc06f80ab02b21c04215890a81cf19e4177400d831201ec037836d06ee000c24f8c9b001a3d6c149400d80060cfc83785090a1e159437880e7008600341fe81271eb2196c3084127893e000c149406f86da127c1bb81f30a12143c2b3807b0312000c5438c9b00de0a44093829280df06242b28567066a127c00186f105320e4c284850f00de))) (q (q (ReplayFast.packedGroup 6 0x1ec05541138b7e07d2055c0ab07a6043c085811307a6042c0878ce50dbe1d421e9c1330a0634ac05ec50503e902ae05580bd021e042c895811382260f4a05ec139015702ac088812b021e042c1a280bd07a70bdc0ae83e4817b39c406f87510176065c0cd871b053102ae05e80a90156028c1a38701096a1b62115c3d30ab61084115422985360a4c11488e4876b045c1da427184e216147924723907e07c21a6cc9506ea328210cc34d04311c6e3218f8106651a3e095868e8e33442c6544669810633f2213d13902fe06d421342b38cd2116205bc0b705660d2a234c8371cd90a262348c9c84ff0a2413f88ec8d1f011c04b42ad83d6205a048c091055a3fbc339433186620eac48544d789ae1a3a05ec0df017a07d229ec90b0a7a246a31cc6610c71089e6388227192d1c5e0c180fb01851b3678d86cc88cf0f7c34941d19c9209940e8422b8456119a082cf5b0209188e31187a0808301043e84715810a032a090c121090d1bfe03a86d881a3063c7c180d08cd7220c1e689c88ccf199c335816e867f1eac19f46fd9a9e35142068c048df7060c37d81348de71cac12c46f1836a33520dccc8516ea06e466a452183e21f0430f4469928e255c234895085a70b4c47a41d38182074a0f7c52103dd1b5e0cd87cc8d9304bc42a46b5832e1faa34fd129224d19b61c888628423084433643f187e2220a195c32b078d140634f810885a70b3416382d312f90f3e07690830a0208521a0c3cf06811a767f68ead04390c6618c81088bbb17742ac41ef83de27120fdc1ed03f51a664d6908302360d2234ac4b70b9d08c625c85c7219508be34a822f04622fba117c22f045a2ff234acc7d191e08cc5f6468780f21ef2335cc8519b208bc64b46679a3a347c2eb85d91b91199607882148cb3326c85d8bf688771964670840117f90f4621d89b2879f22cc88043cb8796269c43b83cf13850f2e1e583d1079a27821e5c8910796220232fc40108323522313cdb91b7e10146d945578aae0a62153c265054e04221e3c0c3078d188e17382148c2700b4061882686530ca40b246098e2a085a2e6c883111e11a444345bf834a0a622abc6230915117622e85568b7b05f40b245b5993e326c2e98ca2844f089c5f9445d8cce21fc1e5888a818f117445f40c38186031a2cfc0f108fd122e24582988aff16e44b245398a5604ca038c0710429111e22385288a570554083451184ae10d488845018b023daa158c107056219ca27fcb99019e325a221c44303f90b0649a89950582260a277cff721ea0adc15a857f213513ae40a899e843316d410c81170265138e27190f489cf05b475589ac89c73fdc729446d88da3272268cc4318de32dc3928cc4890332547e58c54806f00dc5d0446d88da33b2114cc9b19d208a463944599ece22cc2ac44438ab222cc4c744358e5a3eaa145cc9719b208cc5f9405d80ba0a2a098c545026110ae4da853886331494157831908fd10260ef81f4863f1024407913d17850a1e143842a850b012c271831e85030a040b78937050a24aa145c899113e0a2c449442d9202247414288f08853131c31c4281850209f4145897482ef2384487886d121223f40bb8906872b0234295439386021c5a056c0ad014e13021b8c0ed09210db6341836b8006182a162c683000612ec16242c3923e267c1618988830f0abc0c340a58b7e029216fc00309760b7a128c84704a10c9e193878686973e9c42e903e865f1814808432d811e0daa129c35307c2094a181c30d06061342193ce2905d906360c688be8647323436b8c7c863f3ad427f43159106221421d888c84a309447e982588483197c4c5422589aa10d418741b382de1ad44a3418d8e4621aa0c5c3711a2a451c68940c5865a44da003c007018a3a6c0c541878a4a184a0c2c42d10110316062814f82ba04e2062ce9b018a1ebc24f8006818b00ac003818d1d2a031474d8107023239740a78187093e385c32a916b030906360fa8e95018a001c74d810702321cbc8ad831503e2053c0c5c49f0f5d06260fa806b8d0e3b6a031c899112a224c1a58896803b1a546444007803a001c46790bd00c601ac7a886f080d7018c0354185868a3bc42e686f0829f3a6c039813880c7001c00e8480800f04e408880071d36031474a8e05057637bc0314137823a3d6c8ae81ae803b007474d81ff01be00740ff81370272044e0ae802b0b89037619a83a4819b06640c5859f031903160c28136803b144c00e40a58cb616f41a84073833201040448fa709820bda00ece9b003a07d40ff8073026e046c08e915b014a07c427385cd09b60cfa052c01d00d707fc03981f702723a6c18f80de803b01ac2b28e9b03ea00740f8406b83ea07940fb8139000e3a546f78e0502220aec031c00f1911001e6f78063000e3d42031cc4b000f001c00e8e6a80bb0db40c488de800f001c00ec4ed0c9604da003c13903ee006c0fa8007002a007c010811900e6031431382f700c6053c0ff8335065e143c2b385650a26440c89a81f1040e00747218ee30886171c0e28665204e26fc4c590f9051e089200ed1352206006c0fb839309120f841f190f9044a0a1c304824103662e0a003c13903ea006c0fb8def003a144c0ff8137017a045c00380451a5600b418f80a50de23c144174007803637bc00e851303fe07d4285806b226a) (ReplayFast.packedGroup 6 0x108a23fc1f70a3d118e0fb8848887b07dc3fb441b83ee38121f1c1f70bed0f860fb86b4802307dc00843c983ee132a1ddc1f7092d0e9e0fb8494872707dc23f438983ee124a1c0c1f709210de60fb846286e307dc1f1435383ee0f8218ec1f707910c660fb8388860307dc1c042fb83ee0d4a14fc1f70639098e0fb82fa840b07dc102417983ee05e2074c1f701d104260fb8108820f07dc083423183d644fa104c1f7101907be20e841a83a3002416e4199834e07d20bbc5c3052a421c0c340bf8a9e0c0428785090ff60e4a051c1f703ea07940cc801b025607fc08380a3040a082405f40a383ee006c0ff81f503ca04ac03981e3025e03b405182990916190c32d85c703a20d2429c8ea91e960e9c1bc81771e8e10f411841d183ee0cd436440ed83ee086428140a383ee03b411e826503de17ac0e880bd063208141b880a304c620720e8c1e703e9028e0fb85eb047a08141b8860703ee08f40768265053e0dc40e880a283df08f4076826503de0eea21ec747074a10f21ddc23d053107be0fb826301560e5477b81e503de159c1dd454383ee055c2ad44d783ee0e543ed44b983ee1f3a21fc0e3044615521e0c415082e2ff21bbcf670b2e0f0206fc39b087d02f60fb8f5d03c6007c06f80bc86cb07dc1bb434b86ca0d2a20dc41b17f90ff60fb84d684632eac65181d919e507be0fb81ef017903d61cc80f4833b18a4317819c835b065c279854f046206b20eacbfb03aa2fa21c1c4b91965012e02586250ba63acc1fe4081870602021fec1b70a8501a601c842100d1033e20c80310aa502862af80cf07f902060ec851901023a0479c80a08b0706dc370451d899e1474207841d1bb116066ca8daf1a0619a46e4453da28206ea26bc7d71c6101a626b90648017033c01786a10d4e01a40058e3885670acc0fc44b998ae0754648448397e600c45ba42378b921b7424181d721d508d611b823501fa4102106c4b9041a06ba27ec75709f90976263863a81eb09743808017003203d2172c53d00060b922a9c0e30ade166a26ac4d506ea3352119c0e504663bd4713452981f209842c1864089ab36641ba8cc8853f0a7c3fa4027804e1692215c4d510250cae08886988047008c19542b18cc20ac21d6c1f70cad014e0fb805284cb198c1324171822e14a202cc05902e1051e0a383ac83a7154c0e942f783ee0bda181c4cd06050846015821088531354215439380560e4a195c01506550ac62c082b0883f00ac21440cd89b20332202d121080a2ff42038ce0880b101420f8bf48b77136c70f45498a9214fa2ccc03b087d01c672386091e4e01c22bec17d02cd15ee0ff81f50a9e07c218dc1f70635076e0ed891e8aab107439344f1820a0fd222dc13502720b9c50843e5a07e20fc0b243cf803612ec03c8075025a172c36342d3803612ec0b28f770d0e3a620f9c2d303e61552043c01b097605a40b68e99010e04fc01d87bc83e718540f982cb05a224b2004c009079b144c0c3400980120ca64678e2b030d0b9e00d84bb007602b483e4009801204b41a481f503da38ac7fc42e5921621bc1e6891085733dac10cc1e503e9052e2428fec80130a5c004895b029608644b5414b801204cc08b81191e3a0a5c4ad8143029613c415c82bd0cba116c0d7870a8573061c0a585e703ea079c2b4414b80363f540ff40098216043c004812b005310241a44009821e042c0a182e7003612ec15a801f000e0d8c004857b0b863c6c01485f480130b9c0a1800707920024085810f056a02146a9801b0976030c00f836305723ab408883290296202c17283e48297052c83585790afa00a42f843298be63a8c74f814a85730b9c0a1810b021e0ad40048089011a125c00342b5803612ec18d85ba801304440858143003612ec0b082b900120ad42cc815f02c2043c085814305ce006c25d81df03860ca42dd42b582860f3c15a42b9821e042c0a182e7003612ec2bd8def0e5e17dc0ef80c30fe63c6c7518f6a80131a0c31c82b900121d8a31cc2e51d450f061e081ef0785188e84883a48c0b08bc0b745ef835e12e436745a5891215040e940df8cb6194c0ce80de84cb194c1328622859f00ac2d282ce87bb3a8c46783dc8bc71a0c76d4041830601043e8803b1e3917160098241051e06322dfc2911d81166600d81f88173033c05c45858ca6122a2adc5f722b5152e69188cc8a8f18f42958de90c7114a608590728a4b194c40345238c5e18a41f086bc8a0f12ec00c80211fda1b1a282c607212d140681f884102cd13262f786368817141c2a543d7807a04d20c2c185020d0f4e0be81430e450d8e094847084d7000c25d85e304d6102c16e433f867e0d1a05ec0bd021109a67b18500839b042413284c88357066426081cf039a077c1a44187803607fa0a7c051019504c60be871681bf09a40d540bf8a4a20fa05ec525039902ee1cf863c8173157c1eb40ab84c6024408340a988920dfc2944035817602fc01a870280f701ec1d040a386a6061c084407b8c0a1e6431b401b83ee006c03d80ab0146053c01540a3815601ec00d80a301521714098859901760bda055c07b0036028c05480ab00560f4c36c80b905ed02ae05e801b8156000c03d80df01720d8c00d8ce50f65140e0a98178817302e405d85451e3912d62a38f4687cb3bfc36585e50a450f4e09585028157)) (q (ReplayFast.packedGroup 6 0x1d400d802b06fa0e1c70b8efb093e07f432a86f3076a1bec30f81298252135a1c3cc9700de048c1758430824701bc0d18f5902450df619d834d09ba01d4118820d0b560d7c7fc434d8222096218fc5d50be61812174c3570aa1088e5f78c7d044631b208fc2430af2047c2d9419d833a06c2167c07500f21daa158c5dd03c6116205cc02f099a02e20b8c3ed02e1075e0eb8bfa855710643c6429f85a20b0a13bcccd075e3302137c34d0fb21202063c18d0d6e031a136c21f0cf5076e0ed891284bb006c19d84bb09b63ea408882b081bf010c06f42539a82185c69e425198e232a466c837d17e509162fb835a843b0cec0034197866e001a06dc2a3207e022425f814b092501862f0832d0b3a168c2a040358736010c045806109ee065c05780db006a0f8210dcdc30c3237120b0c16302c20c7a10bc67d0c6e132425d83b703fd082e4d583d1137d06de3828c3a836b06d4627404b836e012a0fdc32d055610f20e6c29f07f107265fb842119d1071e00184bb0c25066e1018c7a830b0e441c38cd281ef03dc09c87f1094a0614274867f04a61364015807900ea00b40ccc02703e90616252819881ef03dc292884d06ce130c12840f7859e129401584d90b42066479d852309d2091477185cf0056001c32d833900ea29241bd80f711d206120ccc67f00560f7c084411f8036006202dc579048616c200cc57900b618ac16d863105b2409c10d8217004a008408f8019084605a40e6884482d307b40e381fa829707940e4401980b60b64813857905b618d410d80190042066c363405b8af206642d4805b043604fc8138165029605a20e3c54d0195016e0a18ead033216a42578ef70e5e016a0ccc2c5033225742de844b06920b142bc81ff0cfe066410585b1033613cc314810920ba257412e8f77043a0ba42de81f503e2071c136802d00ea001a136c44b00f243ca12ec26d09ea06bc010839284171414813816c833315e40ff867f041614140cc8fa3047e0fda0ccc20b03fe19fc28290271d9a15e40cd8f3b04ba0b142d8823f033209da105c579033607fc279867f058a18a482e85b10212122c137820b092e0de40038051007600b2245c485000e00ec83e869c81b7036c24544cf800612ec27944b18e2200647ee448983ba03542a0443983ce4342162c1870a260b12207c17d0b7a18d40b3412b825604a400343f782220b6c79d8ecd0fd2126c76783790ab600ec26f805504ed0e560958470809301247c8432d8c6218ac084427f9bea239213ec03f0e2106ae1ca81aa80bb0174196817704fe226413e889487c73ac4421436387c606ba196c89311be0174141817711b50cae08d84b883df103c267851d03de30aa18dc6510cfe41aa159c01b10dd0ac6056813284eb04ac17b422989b20d4c24442158cb60ac413a42058bfa25e20e5c07900ea15143d44097a04a07ac102404597de197c37e40118022025c30380450222042c0878fb902c2072c78290cf0a4a006c25d8337025e40741e3835f08ba199a0e5cf07096212bc0e5810f021625ac756832b011a06aa0e5cf0709623b2c78281610a4a3a8425781551f72043c08581110c0e26b480e80070256041c0ef81cb045105ae2aa857a818708545ab8216808b025c0088045018600fc03a835b0c660dac0c340c3812e00440228f8f1d3204cc0b2811b02320b6431980c3095a0d14075861100360aca061c0971d3205940088045026618cc08c8f8f0036187421c40458676136c7c785ef1d3204cc09c8f1d02ca046c8aa82db05b214ac09c801b097601142b181fe808b18b4102829880230c6c0b5831b002201146c140118022006c08585068023025c38887011db218f425884ad0636006c25d83f71d420d146c1815300220ccc0618503000d0c6e04b801b097600fc19d80750d8e1c441b1903d06be07e204bc607003612ec243809700ea01e419b833b0c1a1c043638711077612b4258810b063604bc061852d07ee02342f98a49065a0b94213818c865b44c4149862682d7136c7838d82812f025c317810b021e3c1c25781ab028202340b540978c0e121c6c180971e0e12bc1968ded02d717d408340978c0e121c00d84bb02d6050c0b3810b021e025c236c409020d05ae303848708da059c0b5811105b911b630384870c5e04447838f0502a612c414d84e703b611b4472462f8c0e121c6c146259dde04ca00ac015003e1bfa307c18f11ed182600d813300ea01e424a835a85a705940a082d28c0f006c23542698ff209a22fbc01b0976043c09484b88beb04ac00345ef9ff63c741c443d7823a12e41eb8e5c8bd7179c2b444b5896a15942f3c4b50cfe0d922e5cf590525172615181cc8b8f0d4c2d841d7970a075c5f445c38b4a32122cdc59b172d16963788c448b3f33bc0da8c4c8b372e9c0da8b9083ef07dc3ea455b83ee1b3a2aac1f70bdd0ad60fb82b4879f07dc1e7455383ee1f5a29cc1f70f4d06160fb8184872b07dc1ca404183ee0102291c1f70a450f760fb83dc84d707dc135426983ee09a20e6c1f7039902ae0fb80aa854b07dc152450383ee140a048c1f701210ab60fb82ac8a5707dc33242a783ee0a9a03bc1f700ed147e0fb852a899707dc2cf449783ee1f9a24ac1f70fa1094e0fb8252892707dc33940cd83ee0332078c1f701e112460fb85ca891707dc307442383ee) (ReplayFast.packedGroup 6 0x6c0ff855d014a2fa408380f31bfd041e61a856713e226443b690ef01a103ce28d866d17f102962ae858708d2123c00286b31d261d843bd8cb3014a32bc3a18cfe814b146c29a8617195d0216014801b0976005c00a86c70936087c04280a517fa03cc25c849506f20dbc01680e1011a041c06f81ef061632d2083c36f17fa041c0f7833b066e07d40f48580820f0dbc00286af1c1e0e8419d83371b2a36bc6e483af105903ce04280a50052006c25d8015002e1b1c24d864f016f060c09682e702d60952052c0870052006c25d8017002a1b1c30682390c9e181c10f80f30492060c08b811d05ce02b40b98107014a1a7c5f68c89000a1ac439980b700360afc04c869f097605cc1248109088902de05b8d268213082c8778065062a04241c283731a220cec68c410981a61aa435587810dda176c497857e814b061c84385a70149041e7ee8711046202de2a1857a810b021400d84bb002e021c079801500521b1c1738183049213e430682390c9e07fc2bd82df036206ba042c4f90052019400d84bb002e0054363809917fa021426087a9097209ec05884f90c0e006c0fa81ff03da15a43378473014726440688882810b126c327860706f202142a9808b023a09541718555080a06d446340298c9e04e405b801b0976005c00a86c70db2022478e857a802f0054327801b00f23e3c78e80170936360c02183430af610e47548e13067d005e03c8f8f0272252474c80170c9e00a47b88165014602de1f18f5081473c7400d81ff0af609a421c81cf1d52159c70984b701d500a603c81391f1e252474c8f1d002e0054327801b02c6010c1a180a3097607d40ff857b005211bc0e2800d068d00a60e78029152e095a051c1f503fe15ec2a780190cfe073c1a584630d29005600d84bb0029018e00f801b05b607fc33f84a504723cec3f4816d016e15ea014c23b0ab612fc1f2402388221f0a00fc10b021e04ac014812b0216043c236814502a6055400f80230222181c0f9806300ba076c6854063828a054c0a88155003e008c09581110216043c303829b035612fc2b9826d0511007e011812b0222042c0878607003612ec0fa81ff03be11c42a780190cfe041c17b851f003e41340a9863d1e963cec16285e7042a04242bd829b00aa018c13f812680470444085810f003612ec0fa81ff03be0e542a7817904ea044c2bd80230146161476d42758216043c0fa81df0a0604ac13a82c50a8d09d6095810b021e07d40ef8349022205dc0bc81450a3e09d4281860703e60ddc229829b03b632721bbc1110216043c0fa81df003607fc2a786970af6028c76d434d86c2121a1a5c67f069509ce33684a90e95071e2a681c6806700cc2c140418036010200cc2d90031052e25e8272811b02340a5409189ba42e2011c17d0121008601080228653006c25d4321825a1a3a18fc5f30ccd00c6018842e862f14041f242eb8b3e3232167c4d90a4509c608d8270836b323c0da8cf0846308c46188c1308063092118c8e3083a271a106c5af041a16aa0cbc60711a504260f381cf0c06042200cc96b000600641b34103893e001c0818197059e0cec0d18f5904163342081c49f032e000c10e8345117e0cdc16782eb03463d6410582cf007e0cdc0d184bb1912040c11885c5115a115c7be83c685d7117419b82ea859f0874167803f0ff90b3e2f98f0502710ad62978cd681d3322420b8bec814f029c3d4815102160ad2029c03b02ba014c0744273895a12dc0d38272801b1424006426f8aca08a201bc037195108f62b683ff084a0f9a111c53906f5024e7c68093020d03360848ea3019a17c2107c66b135506a60ab826282632434001886c824719c43bf862080df09840d4401d803604c41d6833b024601bc26e85f30baa0c4c19b801b003a0a6c31f83770026127c1e5401d824600720d6c571053501be0378b990262014c6ef8ca1035a00fc380836f066e03a464b87d904de157c83b40e9805602240a886d7005a0c840f280e880df325c04c81ad1936048c19b801b067600fc00e829b07d60ddc2ec81ff0346421c03788c50fb20c5c79888d280df1c3403741ad8676327a098cbef02460cdc00d833b007e00ac0d6821109ba1c441078f43192e021c23c8317026208f464c82230af216c464d840107e212941af4223867600fc04381230422137470f81ad0e22083c23c823d19322fbc7a1824f0446251c200838d003908f626e90b921ea093a098c551078615dc2bc81308423096418f420f8de616ba0d6c33b0652048e091818706760db2091c60700ea06b4091833b007e04bc12b84dd030e083c2df823106be06c2107c1f5025e095c2a7835f1f5e16ac54b85210d2608441e481ce835b326c19d8337007e048c1488075035a292411f823d008a324c65189f113ca174c2128d4683fb01d4015876b041e10240fb41a980ea06a40f481f7059e15520d6c02b086a03e41e4802c8247181c0978bef025a0cdc19d812309ba42e42d7843720ba06b41d185890576324c6368c990802212c212872509f6279c61e805f06bd06b609184dd066e04b421b81b31935048e0978337067616d40b785ed09e201144f8401d8c0e07f419b833b1ff2068c8438f59003a13742d885af0af20d7c0d68122803b17540b78293003907f619d81fd119e27dc7fc41fd807e0cec19b834d09ba)))) (q (q (ReplayFast.packedGroup 6 0x1a5c03a80410976233c30f80250395010675883dc805309840bd809680230234008801f003612ec020802902663c747c786251c2a04640568017098241f40458083067e41c4221402980820234008801b097604b401d855300520a4402884b9020e058c08481ff02d219fc23385eb1c75042600d84bb005a0a4416e82130211041e00d80110076010409681070c0e24040148291092a023400f8087090a0e7c34d89910b5e11541e08cb480a3041c00d805100aa15ea083c0750082004401d812d003612ec10c84b88053006c0088041025a00ec24a85530c0e2404046801f09760a6403a8023005212e40168163073e267c4c88219028e1a6c1c1897b082e0b2c5f74041811a181c00f813502361a7c644801b09760044056898b000e072c04582e7108a24044ce81ff20e20904020801f0046058c19140f387660122061c41f02c61efa052c01b0976130403a814f0971026e14884de811b006c0c386830c99004600f860701460afc0618937014a1cfc3718011001225ec046899b216a11f416e408d9c9e3d7c1008c2112cd0046052873f0dc6181c0618937011a028c15f801f0022059c85a817d02860504768899b12f6393c7af820112ce3b8c138814b034a01e41f040118c0e267405287390f16030c49b899101460afc00d887308ca3a34008899f1d4e17ec04d899a8023181c4c880c3126e164c00840a58c0e030c49b8991014602944cf80f3133a164c08386350023121423e898b00220fba083c60701e6267405180a5133e240416c80c3126e023400f801b117607fc14691390cfe275418b40f38c0e028c052899f05b225ec046899100360b1410b860708ca11f4079899a814b030c051861503a20292079c79d027a26641ed86d2814b03cc303899101460afc00d8873133a041c04dc47b1316240404d8533014a4272083c607133a028c0798465018624dc4c882bf133617ec75381071dd226642db8174820f023400f811d026903ce3038991018624dc2ca8615011a007c0b390b50276050c4cd84eb040a22ec226897b0f3a0f6c4cc86d3133a16bc1468d288187023400f801502710236303899101460afc00f827b011a0b5416d8291049208ec14b897b133e259c4ce85fd0b1e16e45fe80b708ca056c04f81230f2a3ba420086e5002e106c09e899b03ea05c40ef40b7803e008a046c6071322028c15f801f126e03cc4cf8595011a059c85a813f0286266c275820512f602dc0618295133a027c3ca86e5027a0f6c20240c3820e24da05bc99f04f61e1414a80b712cd023607980a3011a07443c240b7933623ec05b408d8c0e042c23d80c3052a262c079899f01460afc00d808d10e5030e3038991126e03cc4cf8595003e259c14c800912f6080c63d8e4701864442085c607132224dc079899f0b2a09ec4cd810b12ce0a64004897b04060b2463d899921ea1b4a085c60701e6267c4cd85fb0146056c2328991126e165413d82bf052a267404f87910daa042c10082348217028c079815b0e5e046c084c2dd03ea07a40f2881d20d503ce30389371322028c00d8873003e24040798635090a11f44c580110136058487a822b0a1a08da079c0a305b2007c00d816702fa03cc318862b058a275418b81f505320ab42bd40f3803e059c09f90b50c0e006c079410792ce43740cd40f3932207d40ff867f0a9e0e9c20240b78da60b244cc40a3803e0b4a020c6071202006c439809b126e007c2e8836f0146010405b82bf011a267c31a847d1322164c1e08011178502de3038901003e3bf44bd82c717310106051860706de0564020841b21c1028e3038901003621cc04d8937003e0dbc05182bf011a267c16c897b016e055c020841b0e5e2664140896721b21b6c35680d300ca189205bc01f02ce360c036817d079d028e00f8086811b023404d853306de181c41280a30752029673b8792814718543038460811b181c480408584a6350a041c6070522006c0118163073e38847d882571fda1a7409040158046005c014808305aa211400a801b09760f5c3278607043e07d40ff854f010a023412183f50ab6132c2b586830ace028c1438bed1912001415d8c8b1d2606d43bd8fb2811b211400d81ff002e12ec3d481f50a9e0054014802301060b5404281f1012a41c40e9816307ae0ed4327860704aa3f7405281b1011a159c11440a5803612ec84385a70bfd02360d88333011a028e34f8bed19121004643408d850e231c644859b05d6170c26881b719010216422864f1d6206bc2aa84ad09ea09547fa820c81070ed409a864f0c0e006c25d844b08b6096412780a70866121a014c023002e193c00d82db090a07d40ff86090896010483e854f0cfe04b475684cb21f5008e014801b0976005400b86c70936193c0428587016e02140148065003612ec00b80150d8e026430682390936181c09a84b9092a09ec14b836f014a0e8419d8337004607d404681e9014634046e18da919f6020c6c840a3816207fc30586930cde253c2e680d109d62642011c33706de04d4303801b014607d404681e908ea008c20c8bf8814702c413d806513e243bc05140a5802a005c00d84bb0d8e0de401680e1026a021c014849506de12e4058860d209e0a5c13d80850b0e019404c82bf0472126c30380df1d5207bc05284f90c1619bc05140a58b0e07bc0588607043e) (q (ReplayFast.packedGroup 6 0x2765d091310e1a170c87e813e81230d7c3c24081908a0f5a03fc43b0c8d01f608b81c9195901be64b8bf319ae317466c86190a361084112406785860b440cf406183be12e202dc0ef03223ada026c35d188900fe64b861919b100d615a907d0c7d00c630d821a805304fc5b04005899a335a000c01f03ea32a40148035009a00c40ee80d503d2078c62e805b00aa0cdc01f813719a20cec66a8cb909c22fcc64285d90002333c002841302d21064669836f19b2058c07a87732262111c661400599a20cec66a8c850bb211145f987370d72001202dc055066e04dc668833b19aa32e42708bf3192e016c64285d900c2333c000c42508023a9439887370d161ae4000832480c314dc6688cd5063e052c3e4867d07b9016e02a8337007e04dc19d8cd51972138417c806f03ee335c638814d099a146c071829d0e9e26a42b581cd199d013665481f5005200d419d833719722fcc2e18c4519a2013402d8c710cee333c030829704ae13742bb8faf09120d7c0c340618676335419b8cb919a231146388677199e052c2f1818680b7334419b8035067632e45f9805b066e32e46688bf3020a01842e882951c8e333c3d284010f69018666a8151029605bc26e8579199e13ec24485ad084a0d7c4a6405b807e0a4411f8cd90556333c0fe8faa809b32a419b8cb917e600fc0268c710476016a026cca90676335419b8cb919ae13342708bf30cee333c0a381870aba178c14c824919b2174c27e8fc0806b0cec19b8cb917e600fc0ee80d5043e00d42e18c4519a2013402d8c71214e19dc0308cce80b7016c66780f91ca6391c0ef82a480b70aac3d284250802336438384dd00b61cd42e88440809b00d45f9803f066e0a2c11384dd0af2122465c8c45043e01340ef90e90156187a026cc9719ae077407080f901e2333c0f287a50802317438486b90d8a381c080403597e6077406a8035192e089c116806f190900d60ee80d5006a123403790a6806b1374018811f096500c6096803f03ba03540f48055097100a609c81f5195200d40148ccf006201345f98483030e153c2b3826b00fe04ac729404d806a010466c8bf3009a1064668404d8052333c0188c970e2613bc5ba80350052333c0188cd70082336464b86190516134c02680cf19a1013607c82af04ca0c040c340318052333c01a804119b2335c5f9848304ba2e840188c970102330c07a816c806308ec63880e30246010412e8ba1043e335c66c84d316ea077419a8cb905f201340a08c5d0e1a3114272807d0d5e2f646684029806a010466c8b7519ae2fcc24181dd07b60bf4072840d00ce0cd465c804d006200a411d825d024631c45d0814118ba1c34622872519a100c666c8b7502a6325a014cb7500823364018802900fd00c666b84d30ba200c203fcc710082336414c825b1c6a3342014c04100523362033c035008233645f9821f214e0a2c014c029188a0cd466882ab197100d65ba848303ba44040f181eb18ba03fc033807f199e00d400d816480ff087c0ee80d50b16429c11380618f920184048403599ae00d47338344806b429c7d88cd3006a02a4661406798ba064c66b8bf3174244c40b581c100fe1b0c3528167199e0bf4072869100ce02720b3c21f0b16429c11384b10f9202442e0832c81ff44040f18c5d0326335c5f9848303ba006c0b281671742070403f86c302e2333c07f80e30a5231c207fce9301fd05c674982fd01ca1a44000840119a105ae5d081c10d861a941b78fa082cf317466b8cd5099a059c1b7839b19861df4360875d206638ca0b3c04319aa440466881670e22055664b8b7517e6335c266848319b2054c0aa8619086a033a0b4c4191c19059e66b816301be334c24c9099198505960f481e3056a44c40b181ff0bc6108c1338023053100d601a834482270bec11d82a30226172203ec0e30ade01f434441618086022436c415b83d2108a0aac25b04c238d4638415397e6333c1198cd0819f2fcc0678c7082a333641458f9e829705bc04885d319b1051e654825b052a0a44701809119b1050603f893f038104fe04c91310c7e2dd40978219079d045e1e08bf1083232d2086cc8917da100420c8d2481ef149c1dc40cd856a3b1431f40af8316022c5d74097808602ba020c04100c60872020c041022e006c03180cd012e04fc086814101ee07fa0a0c01b0976168403184d909da3b7c26386cd03c6001c1a88075044504fe02084b50199025e08b824d019a18c431583190082025c36840cd8082006c25d813e8083018c28585130bca177c00d81f90082079c066411780c604e403c8075003612ec26c8117030e159c2b2850906a606640e54117803612ec031884509da192c25c4063830e018c00d84bb0281018e08b82910496092400d84bb0b1a0f8c0fa8063090a0b3c00b860903a613020a2c18f10dd045e2f48509003612ec7a68116828317a409fc4d903622a5c08b8514827b07545f7413b85ae0d9a099c60713dd04ae1538e46824f007c1ad4123832a31c2090c3c1128504666688b7517e6336466a804b1889045e2b3826e82270e0457780251ec615ea088c54f03e9043e00d846b1355042e00f8d82821301d403c8244820f007c7c740ad83d21cbc1b140978aca0d92006c329001901b600f806c80a3007c0994041800e01e402085131ff2001a020c00702ee) (ReplayFast.packedGroup 6 0x23e40a2858f0bfa0bc2000c00500023352014c70d01b61612000c0370052000c0208035056a007c044828b00660c1c04b825d00020e7c05d8031115100ce01a801f009a120c01b804105161574654803319ae336464b8bf30c32108401e8069095215b41938ccf11ae1c62019c029006a0ad402981e5009a0104019801f0ace159405e851701ee00fa029c04d005200d4020801f056a03342cb8517007f1c642348ca90906157418686f90ec2335c01f8534809b00a401a82b5006e00cc19d83fd03ea00ec0448003097607940fb87df02b23d1201ac567008200dc01981f5006a0cec1fe85530672058c0268f6700f500d6019803703ea00d429d815a806b07d401a856503e2007c78e4035806600dc00f85670aca01040018219022600d4654801f0136336201ec0c119a500d625d8160806700a4019803500a613b402c803d2262192c2114053805200f4898803302ba00f400188450af500f600184bb000e00dc01d805301121ea2019c0290c7e0ad4044800309760864039800700761ea2014c029006a010400184bb006600f401a8567093a247a026c50f0a12144c001803b02ae06a419c84bb03ea0ff40ae855303ee3d9c1d08023005a07943dd8823053100f601a804119a6335c30b8cd8806300c4042402988ca00a201ac00519a900ce1ef8e3a805300cc33f800303ea182c01480410cfe000c25d85090a1e030a019c1f5006600d424f889d051e0a0c48e817711e100d624f8900806700d401989010ace385a019c035005202642a78003097600f4303886f123e19d43078033016a0194488916b0a26007c36c80170c4900f601a85671c2e0afc01a8567008200a400184bb123e019c0188159017d00d60148099000a000c3498dc10bc63b6c035866f123a240444e886f028a0a3c17a86ef0d5a034c0b190fd1a7e078c7b5806680672404437857505dd001601b8005003e2fca002ccd7000a000c2ae80fd009a00d401e8ca9007201741b7839d0e1e330c37c85190ec20bb4214806f16ea00cc66c861902c6325a037c16302b20ad410c81f680bb000c27c80fd009a00d401e8ca9007215741fe87a302c601dc08880d91c560ad402e806e80ef13e45ba800301fa013401a803d195200e4002855d188a4404142405d82b206740568076807b13e40218163073e3ec41fe907d051633440aa8118806b013407e84f9006a32a40b18fb100b900d601e8c85009a335c002855d007200d41b7839d0e1e330c37b86f90d1a1d84048842b00aa03640b182b4806b0c1c01d8cd7000615742cc816320fa1c647058035085100f627c8c85037200f2048c4f9015501360488ccf009a32a400282fe8067335c27c80050d2615740198c4502220d7c71581f503c631747f582b504924094835409182220242055cc450b4a0d3a048c4f919a602ac0268ca9018a12bc20e8039000a0c3c37c876119ae061400180cf0f2e0244642810f07420d1c25d81a902e610fc07c8c70812313e40268ca90072335c0c28cd3083a001418786f90ec202ac06284af019e1e5c7158090819f13e466b80050aba14d418185190a36330c62e81f5043217e488085c307a607da062c57709f2133c1af8e2b1f5d013627c8cd3015613740268577099e0782026ccd319ae000c06f8cc306fe14641838001015600142ae8ccf080e031429a86150f2e033c3a98fe1069e013465c40cf8892383c3908fb507d231746388243201103163ae875f0e421a3425387768157335c00280030aba33640608ca901be02ac66140c199b203f401c866d04e6146c10f828b214e036c62e40ab8c2e14641bf866d0a6a00043af868d0942174c668405d84b20c7a01ec27b09f2068c7fa80ce806f07d4014c49f005200dc054830700020cec6688107057500de02e8029008218546b780371952157401e913101560dbc18686f90ec2128c66b40ab87aa027624f890a807b00a402e867f000601043f881e5013a081c0558ca90976043c09080ed000e00f403a812881570cbc1d2409d8cfe07940f1850f0a1202a42a7800309763d9c70983391da63aa4293800705f604ec2ab405d893e00a4020805d122632a4668841519b1017602e80290ace01042a78003226218fc66c81e5000e03b40898ca901372fcc1108c7080bb00a42b3850f0a1201042a7800309762e84032805d013644c409f81e303ca321403a80790c1a0c740e5825105f6009a04dccd1005201046b7803719520ce41ea830d0df21d8437a868b0d823d9c0ee8ba10136078c654855d19ae32e4622842b0f4a330c2a48cce8137335c0e08c5c80bb02a40cb90ef07aa02a4014819706723d9c03280411ade00dc65481dd00062e8418686f50d760174898813f19b2078c64285d719f23fc46c6405d99b2226c434889919a2175c06b402980d601745d0802900ca04fc0558ca9025e2fcc6688417122501766428029034602a400184bb013a0174062807500f2046c04d80c1097102760548cd5013a033e0cb85d919a100a6003854f06be01ac05481dd019e078c8808029015618fc0cb88d5118e1e142c78cd8805344045d08ca9113a335401481a11889033e2a7835f00d602a489880ab113a0d0488081a5034e2a34198890104f62474001886f031e1d943748779123e1a4c23289130b1e06fc66c88f90f0a0ada055c30700022272054c5130bc5))) (q (q (ReplayFast.packedGroup 6 0x864718866f073e232c0238bef1936004406880290566105c1c140298c923242004c0150b5e00340148037025e00240b7803b0aa60a6401f8693002a01140f985b4805300dc2a9803b002a0b740148072806f001c0068007006e0d1c05b8fb1002d015e3038003009a0002023c0670021011615c8348806f00dc01ccfd5010100de00a836d0b5d00be36e85d3225d00760438036801713541df8ba6801317b410f800909e2394c07c84e300ae3bf2004c5ed045e002414a8e1d0016196403f860713220b341494009845e196410f8e4705321744023800917de00740228469192200e418790050889002603f80090581002e5f7800b005e326423482fe80b7181c4c54053811e07da027c01f00da15f4013810a8093016c1aa4047858a1fb4301860100ba061a021c0790149009e0138108806317840fd402d803e1822013c12f079d008e00b801f011a189200bc187005a007c78e80231f1e0a5c148800d04f6181c0018031057e0b5400b847b068a0d1c000838911660e6402186070576009a021c07f0092013a00bc01f0006005c0068347062203aa018c01f002e010c00680a3068e0224041402d85b6061c00a80a2804f181c0cb88c70062181c46a858f0a960042006c1870ace159400f802d1f1e021414883cd00c6009c231800d03023c74023402783ea021400085670aca143c0018509003e00b47c78291079a018c13d8607057e0b6c16a8053066a005c1f18f1d008607c40138ea906e201a403e8cb7009326444f889f301ce19e437389c9130234bc1d8804880fb26444f889f301ce19e437389c9130234bc0794069803e01fa029c08505aa159c2b28003003e00b47c7821f00c6181c234807d0412444400080530c463aa403480950d0a108a03ec01f005a3c7202dc1d708421b72016c0850522087c0318607003e01d403c812d067600b4011807108d2061c001808b1f1a016c0f2809102c601f404ac91306aa19240eb409188d2087c28889130706192409e4085879a018c27c8607003e021419d806504f601f44a38991122627c446382cd0a7a039a045c07d00a5021600f83cd0c49020600f8624808f007c14884cb04ad00a614c869306d607d4014814903bd00be0058c90805b00040c34021801e001a001c08b003e1534010801506be19fc001830103ea010476c85250a620f140648339066a001c74c80810fde011c2ee855906c21144042802f01f600b2045c08b001e022c2a68079004204b40928070811711dc24f801f1e3a41c43128051002e008c0178359069902062a6856901020dc417d802103ea14c41e2833506720d6402381c7005e3a6407d40818a1e0034040835701b9006e1948686800b006c002408780360512030c32900c1021600d811281030ca4174407b8036031a03bc01b0e2901ce19487de80e30ca425c406f80361712034c01b0af50176194840a80b7006c0a7405986520c82029c01b041d004e00d8012809b006c0c6404b80360902021c3290db100fe19484c4807b006c065402d865200b2019c01b10e900c600d886a805f0ca4260402b8492248a00cc44f071e446a001c0030976119a00ac67f002a058c0fa8edb00821fc200ac67f000612ec2338e3b03ea010476d400b9942007400583450016327c00a8b99003a2db464b80b9187a0e3c2af84ff003200bc266802b014232541cc813080571c748994019802a2e640058c9f003a2db464e8397192e0d1427f855f017230f41ec871f0d4e1dc438e8c54802b002c64f8c970abe00741a28043193600ac00c8c9d071600540188ddf007a04cc20983fb17de00cc64c403d9bbe325464d8c9d003a0d14021802b0d263cc404380331932117c4dd40338aee016a018cc9b192e32740058c9f0abe328c31e84110c2e04cc79889f2802b326c18984dd002a328a00cc01d068a3ec40af8ca3193e326c00e8b6d17de08440258fc5187a399c636400b866a006464e85bb192e324c64d801d16da2e6427f8031073203d40d68fb919322fbc07280411946002c394823c806300bc6498c950fb20c2438286a30aba30f418291328033326c00c84650b0e104430b863d093227ca00cc04119450056208810e801f003c01a836f0062000400184bb00f200f40a18263001e00d41b7801f093e0cec19b8845039604d41958e7505ca005477e9139055207d200ac03d0d2600640a18009006a0dbc00a808901160af40388789006500f601e805f00ea000c25d80790c1a003c01a836f003e005424f8845026a1cbc29586851f2622cc29880010ad2114c18d832305c900f613c8075000612ec03c860d001e00d400f8015093e00f401f867f108a072c12f8001015e0cec175838f0b3602242bd403f801e00d400184bb039602bc19d836a801f09e4007403d803e2114397400f803e00547a7800e806b005401a803d04f2003a01ec07900ea007c00184bb108a0caa01ac03d003e005424f8003097601d403c80350c1a21140e58c89014e09e408483bb004a0afc7468465090a11ec0d983f3021a27cc4f589f10bf616441798010807b040c00f8c7f01d2043a01bc901123a244c48f87650dd61e042c782e111e100d600f8075010100ce24f800300020dac0fa857b0cde0ac40e181bd0112025412085c5053e215c15082ee8063000c057907b175d005600f8014800b2474480842d123e) (ReplayFast.packedGroup 5 0x68c08a81f5057e001400f8001001a09ec7a080090a9e3b6c1af89011226247c48e866f003a021c17a858f05221ba447582dd0ef219143e28465013d0016006836b03ea1954341867f000a007c0018a970f0a158400583d2800b07d400f8009014644bc01181e5079d000e0158021000200241d5847b074a000c0d180050d0611fc123893d004a00a41a34005868e000400483ab003e003c3498021074a000c23d901108ca1a047a0807900ea04b40498127067a006c15f90b70e8211a44908299043e375404a80490009003e000802100120e94001834700aa009c096809303d200f2003c36f006a001a005c0090e1a0a6a000c009014600840168249002e0084000849f005a0a5c01b802b00160cdc0d18f590415002e010802d0012028c12480108003127c0018021005a0a5c00580130001002e02b8021005a0a44015800100160d144598014801700240078747000209f4005402d83ea00cc0048031005a0744746804e80630024051402d8a9e00cc01684dd0cfe0b142e3402d801e00243a381f5006201d403c8021025a04bc0198009004e00b4030840f043207a40e882dd10760a62018c09d00720084015800f001207d4018911b03c600ea018c03903ea00c401580090536078c22781d9221100c60048021001e00c401dc05900a100c601081f50a9e00cc0188080807300ec24f88be806700cc01580388067008401b802b04f6003c032812f0006127c01f833700023f5403d804b0026002c019818f0eca268c37586bf04ee174c0dd400b806e00ac00780090016174c679838f06ea2f4a01fc0030116000201bc037001e00241de403b801e00243a3403780761a0c01b403b893e00cc24f89bf007e0474004804f0146124410c912f007500fe24f89b3093e00fc4e0867f006d00fe010805b04f6348c2c7810e8077181c485403786d600ae00680208033023485b400f8006003a00ac0090031003e00780148053014c00d40158002127c172400f802a000c014800f0002002401580b303120132015c02900120a6c0fa836b0bc619fc3c28001001207d42f1806b002600bc0bf4029801a003c0034015800614fa007c0010012000c29f800f0a260cec020912f0dba004489c849f0bae004a008c003000204bc303808a801f0024001853f053600040bf800f03ea04b424f836b015212ac33f801306d200ac017400f800600040049139093e0134213805f1c5601ba004c0370076000c00480a90a26068c03a908700ee04b40384009806e003c004801102c602da008c009043e003434980370aa609ec001803b00ca005404c8075025e04b424f80b7008601140388edb0162)) (q (ReplayFast.packedGroup 1 0x340d180031e82002400f8005009e028c046801900460cdc01382190b961b740eb817f083200bc4f84005801200140188019009d001600480a3001a) (ReplayFast.packedGroup 0 0x61c00080070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24845 : (runProg 6 (evenMask 217) (s24845,get4 s24845 0) p24845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h76 h78 h82 h84 h86 h88 h96 h100 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u78 (R u76 Z785 76) 78) 79)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4502,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,(R Z5859 u48 48),Z1235,Z1235⟩,⟨Z2140,(R Z7063 u108 108),Z2140,Z2140⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z201 1),Z4881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1398,(R (R Z6184 u18 18) u82 82),Z1398,Z1398⟩,⟨(R u78 Z2389 78),(R (R Z7229 u18 18) u82 82),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R (R Z5369 u48 48) u86 86) u96 96),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6555,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),(R Z7484 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3642⟩,⟨⟨(R u79 Z750 79),(R (R Z5689 u48 48) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1933,Z6819,Z1933,Z1933⟩,⟨(R u113 Z2956 113),(R Z7762 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4604,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1289,Z6015,Z1289,Z1289⟩,⟨Z2156,(R Z7158 u108 108),Z2156,Z2156⟩,Z3200⟩,⟨⟨(R Z272 u14 14),(R Z5222 u84 84),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1471,(R (R (R Z6208 u18 18) u82 82) u104 104),Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3359⟩,⟨⟨(R u79 Z551 79),(R Z5495 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1787 u36 36),Z6615,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z7671 u104 104) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩,⟨⟨Z940,Z5791,Z940,Z940⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z6910 u18 18) u82 82) u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2998,(R Z7806 u118 118),Z2998,Z2998⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4668 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1320,Z6091,Z1320,Z1320⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z7179 u18 18) u82 82),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z340 79),(R Z5283 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1501,(R (R Z6232 u18 18) u82 82),Z1501,Z1501⟩,⟨(R u113 Z2535 113),(R (R Z7264 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3517⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z5558,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6668 u118 118),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2806,(R (R Z7716 u104 104) u118 118),Z2806,Z2806⟩,Z3745⟩,⟨⟨Z1046,(R Z5813 u48 48),Z1046,Z1046⟩,⟨(R Z2024 u104 104),(R Z6999 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3050 127),(R Z7827 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4272 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4720 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,Z6148,Z1369,Z1369⟩,⟨Z2345,(R (R (R Z7197 u18 18) u82 82) u108 108),Z2345,Z2345⟩,(R u127 Z3256 127)⟩,⟨⟨Z406,(R Z5331 u86 86),Z406,Z406⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6456,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z7282 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3593⟩,⟨⟨(R u78 Z716 78),(R Z5599 u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1912,(R Z6724 u104 104),Z1912,Z1912⟩,⟨(R Z2881 u24 24),Z7742,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3813⟩,⟨⟨(R Z1154 u24 24),Z5835,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2095,Z7026,Z2095,Z2095⟩,Z3101,(R Z4406 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4524 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1261,(R Z5869 u48 48),Z1261,Z1261⟩,⟨Z2144,Z7129,Z2144,Z2144⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z226 65),Z4895,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1405,(R (R Z6191 u18 18) u82 82),Z1405,Z1405⟩,⟨Z2401,(R (R (R Z7233 u18 18) u82 82) u108 108),Z2401,Z2401⟩,Z3317⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z5384 u86 86),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R Z1733 u36 36),Z6568,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2679 100),(R Z7638 u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3651⟩,⟨⟨(R u79 Z754 79),(R Z5704 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1937,Z6893,Z1937,Z1937⟩,⟨Z2966,(R Z7768 u118 118),Z2966,Z2966⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1295,(R (R Z6035 u18 18) u82 82),Z1295,Z1295⟩,⟨Z2229,Z7162,Z2229,Z2229⟩,Z3209⟩,⟨⟨(R u78 Z284 78),(R Z5234 u84 84),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1481,(R (R (R Z6215 u18 18) u82 82) u108 108),Z1481,Z1481⟩,⟨(R u49 Z2518 49),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3394⟩,⟨⟨(R u76 Z593 76),(R Z5514 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u100 Z1797 100),(R Z6624 u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2750 u118 118),Z7684,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3706⟩,⟨⟨(R Z964 u84 84),(R Z5797 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1975 u118 118),(R (R (R Z6915 u18 18) u82 82) u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3009,(R Z7813 u118 118),Z3009,Z3009⟩,(R Z4036 u48 48)⟩⟩,⟨⟨⟨Z88,(R Z4680 u48 48),Z88,Z88⟩,⟨Z1327,(R (R Z6102 u18 18) u82 82),Z1327,Z1327⟩,⟨Z2300,(R (R (R Z7183 u18 18) u82 82) u108 108),Z2300,Z2300⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5296 u84 84) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1507,Z6292,Z1507,Z1507⟩,⟨(R u113 Z2540 113),(R (R Z7269 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3536⟩,⟨⟨(R u79 Z657 79),(R Z5570 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,(R Z6676 u108 108),Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z7722,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩,⟨⟨(R Z1070 u86 86),(R (R Z5819 u48 48) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2029,(R Z7009 u104 104),Z2029,Z2029⟩,⟨(R u127 Z3061 127),(R Z7831 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4768 u84 84) u86 86),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1376,Z6156,Z1376,Z1376⟩,⟨Z2354,(R (R Z7201 u18 18) u82 82),Z2354,Z2354⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z434 65),(R Z5339 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6512,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3615⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5606 u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1920,(R (R Z6751 u18 18) u82 82),Z1920,Z1920⟩,⟨(R (R Z2906 u104 104) u118 118),Z7747,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3823⟩,⟨⟨(R u88 Z1161 88),(R Z5841 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2108,(R (R Z7038 u18 18) u82 82),Z2108,Z2108⟩,Z3112,(R Z4444 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4538 u48 48) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1268,(R Z5947 u118 118),Z1268,Z1268⟩,⟨Z2148,Z7133,Z2148,Z2148⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z237 65),Z4901,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1423 76),(R (R Z6196 u18 18) u82 82),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7238 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3325⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R (R Z5393 u48 48) u86 86),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨Z1737,(R Z6584 u108 108),Z1737,Z1737⟩,⟨(R u100 Z2687 100),Z7644,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5734 u48 48) u96 96) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1941,(R (R Z6901 u18 18) u82 82),Z1941,Z1941⟩,⟨Z2978,(R Z7792 u118 118),Z2978,Z2978⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4636 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1304,Z6068,Z1304,Z1304⟩,⟨(R Z2236 u108 108),Z7167,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3216⟩,⟨⟨Z300,(R (R Z5243 u48 48) u84 84),Z300,Z300⟩,⟨Z1492,(R (R Z6220 u18 18) u82 82),Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R (R Z7254 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3413⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5531,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1808,(R Z6640 u104 104),Z1808,Z1808⟩,⟨Z2769,(R Z7695 u118 118),Z2769,Z2769⟩,Z3725⟩,⟨⟨Z969,(R Z5801 u106 106),Z969,Z969⟩,⟨Z1980,Z6974,Z1980,Z1980⟩,⟨(R Z3015 u106 106),(R Z7817 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R Z4218 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4696 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1336 u82 82),Z6131,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2326,(R (R Z7189 u18 18) u82 82),Z2326,Z2326⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z374 u24 24),(R (R Z5307 u48 48) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1515,Z6348,Z1515,Z1515⟩,⟨(R u49 Z2544 49),(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3561⟩,⟨⟨(R u78 Z702 78),(R Z5577 u48 48),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1894,(R Z6688 u108 108),Z1894,Z1894⟩,⟨(R u127 Z2846 127),(R Z7728 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩,⟨⟨Z1075,Z5825,Z1075,Z1075⟩,⟨Z2046,(R Z7014 u118 118),Z2046,Z2046⟩,⟨Z3071,Z7837,Z3071,Z3071⟩,(R (R Z4298 u48 48) u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4824,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1388,Z6168,Z1388,Z1388⟩,⟨(R (R Z2370 u14 14) u48 48),(R (R (R Z7220 u18 18) u82 82) u104 104),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5348 u48 48) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1629,Z6536,Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R (R Z7291 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u15 Z728 15),(R Z5639 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1925,(R (R Z6755 u18 18) u82 82),Z1925,Z1925⟩,⟨(R u49 Z2932 49),(R Z7753 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩,⟨⟨Z1181,(R (R Z5848 u48 48) u106 106),Z1181,Z1181⟩,⟨(R Z2130 u106 106),(R (R Z7043 u18 18) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R Z3120 u108 108),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4552 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1285,(R (R Z5964 u18 18) u82 82),Z1285,Z1285⟩,⟨Z2152,Z7144,Z2152,Z2152⟩,Z3195⟩,⟨⟨Z247,(R (R (R Z5197 u84 84) u86 86) u96 96),Z247,Z247⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z6203 u18 18) u82 82),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R Z7242 u18 18) u82 82),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,Z3352⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5408 u48 48) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1765,(R Z6604 u104 104),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z7664,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5739 u48 48) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1955,(R (R Z6906 u18 18) u82 82),Z1955,Z1955⟩,⟨Z2989,(R Z7800 u104 104),Z2989,Z2989⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4656 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1314 u18 18),Z6080,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2241,(R (R Z7175 u18 18) u82 82),Z2241,Z2241⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1496,(R (R (R Z6227 u18 18) u82 82) u118 118),Z1496,Z1496⟩,⟨(R u113 Z2531 113),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3420⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R Z5540 u96 96),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u100 Z1854 100),(R Z6656 u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2776,(R Z7710 u118 118),Z2776,Z2776⟩,Z3733⟩,⟨⟨Z990,(R Z5807 u48 48),Z990,Z990⟩,⟨Z2015,Z6993,Z2015,Z2015⟩,⟨(R u63 Z3025 63),(R (R Z7823 u104 104) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4712 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1340 u82 82),Z6139,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2338,(R (R Z7193 u18 18) u82 82),Z2338,Z2338⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z379 u24 24),(R (R Z5323 u48 48) u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u78 Z1536 78),Z6428,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u113 Z2569 113),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3575⟩,⟨⟨(R u78 Z706 78),Z5584,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1901,Z6700,Z1901,Z1901⟩,⟨(R u127 Z2852 127),Z7733,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3799⟩,⟨⟨Z1096,Z5831,Z1096,Z1096⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z7018 u104 104),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z3091,(R Z7845 u108 108),Z3091,Z3091⟩,(R Z4354 u48 48)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4876 u106 106),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1393,(R (R Z6175 u18 18) u82 82),Z1393,Z1393⟩,⟨Z2382,(R (R (R Z7225 u18 18) u82 82) u118 118),Z2382,Z2382⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5359 u48 48) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6547,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R (R Z7378 u104 104) u108 108),Z2647,Z2647⟩,Z3635⟩,⟨⟨(R u15 Z739 15),(R Z5658 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1929,(R (R (R Z6759 u18 18) u82 82) u108 108),Z1929,Z1929⟩,⟨(R u113 Z2947 113),(R Z7757 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5855,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2135,(R (R Z7049 u18 18) u82 82),Z2135,Z2135⟩,Z3124,Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4510,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1236,(R Z5863 u48 48),Z1236,Z1236⟩,⟨Z2141,Z7118,Z2141,Z2141⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z4885 u48 48) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1399,(R (R Z6186 u18 18) u82 82),Z1399,Z1399⟩,⟨(R u78 Z2390 78),(R (R Z7230 u18 18) u82 82),(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z5371 u86 86) u96 96),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6559,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2672 u36 36),Z7487,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3644⟩,⟨⟨(R u79 Z751 79),(R Z5692 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,Z6873,Z1934,Z1934⟩,⟨(R u113 Z2958 113),Z7763,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4606 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1291,Z6019,Z1291,Z1291⟩,⟨Z2189,Z7159,Z2189,Z2189⟩,Z3201⟩,⟨⟨(R u78 Z275 78),(R (R Z5224 u84 84) u96 96),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1478,(R (R Z6210 u18 18) u82 82),Z1478,Z1478⟩,⟨(R u49 Z2510 49),(R (R Z7247 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3372⟩,⟨⟨(R u79 Z555 79),(R Z5499 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1788 u36 36),Z6616,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R Z7672 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩,⟨⟨Z941,(R Z5792 u48 48),Z941,Z941⟩,⟨(R Z1972 u104 104),(R (R Z6911 u18 18) u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3002,Z7807,Z3002,Z3002⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4672 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1321,(R Z6095 u118 118),Z1321,Z1321⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R Z7180 u18 18) u82 82),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z5288 u48 48) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1502,Z6255,Z1502,Z1502⟩,⟨(R u113 Z2536 113),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3524⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z5562 u48 48),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6670,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2814 63),(R Z7717 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3746⟩,⟨⟨Z1063,Z5814,Z1063,Z1063⟩,⟨(R Z2025 u104 104),Z7000,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3051 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4278 u86 86)⟩⟩,⟨⟨⟨Z139,Z4724,Z139,Z139⟩,⟨Z1370,(R Z6151 u108 108),Z1370,Z1370⟩,⟨Z2347,(R (R Z7198 u18 18) u82 82),Z2347,Z2347⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5333 u86 86) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6472,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3596⟩,⟨⟨(R u78 Z717 78),(R (R Z5601 u96 96) u106 106),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1917,(R (R Z6731 u18 18) u82 82),Z1917,Z1917⟩,⟨(R Z2883 u24 24),(R Z7743 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3814⟩,⟨⟨(R u88 Z1156 88),(R Z5838 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2102,(R (R Z7029 u108 108) u118 118),Z2102,Z2102⟩,Z3106,(R Z4408 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4528 u96 96) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1264,(R Z5870 u48 48),Z1264,Z1264⟩,⟨Z2145,(R Z7130 u104 104),Z2145,Z2145⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z227 65),(R Z4898 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1407,(R (R Z6192 u18 18) u82 82),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7235 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R Z5386 u48 48) u86 86),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R Z1734 u36 36),(R Z6576 u104 104),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2681 100),Z7639,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3661⟩,⟨⟨(R u79 Z755 79),(R (R Z5721 u48 48) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1938,Z6895,Z1938,Z1938⟩,⟨Z2968,(R Z7774 u118 118),Z2968,Z2968⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4624 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1298,(R (R Z6036 u18 18) u82 82),Z1298,Z1298⟩,⟨Z2230,(R Z7163 u108 108),Z2230,Z2230⟩,Z3210⟩,⟨⟨(R u78 Z288 78),(R (R Z5236 u84 84) u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1482,(R (R (R Z6216 u18 18) u82 82) u108 108),Z1482,Z1482⟩,⟨(R u49 Z2524 49),(R (R Z7251 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨(R u76 Z594 76),(R Z5517 u48 48),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u100 Z1798 100),Z6628,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2755,Z7689,Z2755,Z2755⟩,Z3718⟩,⟨⟨(R Z965 u84 84),(R (R Z5798 u48 48) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6916 u18 18) u82 82),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z3012 u106 106),Z7814,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1330,(R (R Z6103 u18 18) u82 82),Z1330,Z1330⟩,⟨Z2316,(R (R Z7185 u18 18) u82 82),Z2316,Z2316⟩,(R u63 Z3242 63)⟩,⟨⟨Z349,(R Z5298 u84 84),Z349,Z349⟩,⟨Z1509,Z6312,Z1509,Z1509⟩,⟨Z2541,(R (R (R Z7270 u18 18) u82 82) u118 118),Z2541,Z2541⟩,Z3538⟩,⟨⟨(R u79 Z658 79),(R Z5573 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1873,(R Z6679 u108 108),Z1873,Z1873⟩,⟨(R u127 Z2837 127),(R Z7724 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3767⟩,⟨⟨(R Z1071 u86 86),(R Z5820 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2033,Z7010,Z2033,Z2033⟩,⟨(R u127 Z3062 127),(R (R Z7832 u104 104) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4288 u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4780 u48 48) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1381,Z6159,Z1381,Z1381⟩,⟨Z2356,(R (R Z7215 u18 18) u82 82),Z2356,Z2356⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z437 65),(R Z5340 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6527 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3616⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z5623,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨Z1922,(R (R Z6752 u18 18) u82 82),Z1922,Z1922⟩,⟨Z2912,(R (R Z7749 u104 104) u108 108),Z2912,Z2912⟩,Z3826⟩,⟨⟨(R u88 Z1162 88),(R (R Z5843 u48 48) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2121,(R (R Z7040 u18 18) u82 82),Z2121,Z2121⟩,Z3115,(R Z4454 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4540 u48 48) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1273,Z5959,Z1273,Z1273⟩,⟨Z2149,Z7134,Z2149,Z2149⟩,Z3175⟩,⟨⟨(R u65 Z238 65),(R (R Z5194 u84 84) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1424,(R (R Z6199 u18 18) u82 82),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7239 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3326⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u100 Z1750 100),Z6587,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2690 100),(R Z7645 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5736 u96 96) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1942,(R (R Z6902 u18 18) u82 82),Z1942,Z1942⟩,⟨Z2981,Z7793,Z2981,Z2981⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,Z6072,Z1307,Z1307⟩,⟨(R Z2237 u108 108),Z7169,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3219⟩,⟨⟨(R u15 Z308 15),(R Z5245 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1493,(R (R Z6223 u18 18) u82 82),Z1493,Z1493⟩,⟨(R u113 Z2528 113),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3415⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z5533 u96 96),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1817,(R (R Z6648 u104 104) u118 118),Z1817,Z1817⟩,⟨Z2773,Z7696,Z2773,Z2773⟩,Z3726⟩,⟨⟨Z978,(R Z5803 u48 48),Z978,Z978⟩,⟨Z1983,(R Z6975 u104 104),Z1983,Z1983⟩,⟨(R Z3016 u106 106),(R (R Z7818 u104 104) u108 108),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R (R Z4238 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4704,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1337,Z6132,Z1337,Z1337⟩,⟨Z2328,(R (R Z7190 u18 18) u82 82),Z2328,Z2328⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z376 u24 24),(R (R Z5308 u48 48) u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1518,Z6407,Z1518,Z1518⟩,⟨(R u49 Z2546 49),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3563⟩,⟨⟨(R u78 Z703 78),Z5579,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1896,Z6691,Z1896,Z1896⟩,⟨(R u127 Z2847 127),Z7729,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩,⟨⟨Z1084,(R Z5828 u48 48),Z1084,Z1084⟩,⟨(R (R Z2051 u36 36) u48 48),Z7015,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z3085,(R Z7838 u118 118),Z3085,Z3085⟩,(R (R Z4300 u48 48) u86 86)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4855 u48 48) u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1389,(R (R Z6170 u18 18) u82 82),Z1389,Z1389⟩,⟨(R (R Z2372 u14 14) u48 48),(R (R (R Z7222 u18 18) u82 82) u108 108),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z447 65),(R Z5350 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1630 u24 24),Z6539,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u15 Z730 15),(R Z5643 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1926,(R (R Z6756 u18 18) u82 82),Z1926,Z1926⟩,⟨(R u113 Z2940 113),(R Z7754 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩,⟨⟨(R u88 Z1218 88),(R (R Z5849 u48 48) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2131 u106 106),(R (R (R Z7046 u18 18) u82 82) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3121 u108 108),(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4592,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1286,Z6007,Z1286,Z1286⟩,⟨Z2153,(R Z7150 u118 118),Z2153,Z2153⟩,Z3196⟩,⟨⟨Z263,(R (R Z5200 u84 84) u86 86),Z263,Z263⟩,⟨Z1447,(R (R Z6204 u18 18) u82 82),Z1447,Z1447⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R (R Z7243 u18 18) u82 82) u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3353⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5412 u48 48) u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1782,Z6608,Z1782,Z1782⟩,⟨(R u49 Z2707 49),(R Z7665 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5743 u48 48) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1957,(R (R Z6907 u18 18) u82 82),Z1957,Z1957⟩,⟨Z2990,(R (R Z7801 u104 104) u118 118),Z2990,Z2990⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4658 u48 48) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1315,(R Z6083 u108 108),Z1315,Z1315⟩,⟨Z2245,(R (R Z7176 u18 18) u82 82),Z2245,Z2245⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5264 u48 48) u84 84) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1497,(R (R (R Z6228 u18 18) u82 82) u118 118),Z1497,Z1497⟩,⟨(R u113 Z2532 113),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3498⟩,⟨⟨Z618,(R Z5541 u96 96),Z618,Z618⟩,⟨(R u100 Z1860 100),Z6660,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2777,Z7711,Z2777,Z2777⟩,Z3735⟩,⟨⟨(R (R Z996 u18 18) u24 24),Z5808,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2016,(R Z6994 u104 104),Z2016,Z2016⟩,⟨(R u63 Z3037 63),(R (R Z7824 u104 104) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4714 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z6140,Z1341,Z1341⟩,⟨Z2342,(R (R Z7194 u18 18) u82 82),Z2342,Z2342⟩,(R u127 Z3253 127)⟩,⟨⟨(R u88 Z382 88),(R Z5327 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u78 Z1545 78),Z6439,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u113 Z2570 113),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3578⟩,⟨⟨(R u78 Z707 78),Z5586,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1905,(R Z6703 u118 118),Z1905,Z1905⟩,⟨Z2855,(R Z7739 u118 118),Z2855,Z2855⟩,Z3800⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R Z5832 u48 48),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2083,(R (R Z7020 u104 104) u118 118),Z2083,Z2083⟩,⟨Z3093,(R (R Z7848 u108 108) u118 118),Z3093,Z3093⟩,(R Z4356 u48 48)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4877,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1394,(R (R Z6176 u18 18) u82 82),Z1394,Z1394⟩,⟨(R u78 Z2383 78),(R (R Z7226 u18 18) u82 82),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u63 Z3273 63)⟩,⟨⟨Z455,(R Z5362 u86 86),Z455,Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6548,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R Z7393 u118 118),Z2665,Z2665⟩,Z3637⟩,⟨⟨(R u79 Z747 79),(R (R Z5659 u48 48) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1930,(R (R Z6761 u18 18) u82 82),Z1930,Z1930⟩,⟨(R u113 Z2952 113),Z7758,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5856,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2137,(R (R (R Z7051 u18 18) u82 82) u118 118),Z2137,Z2137⟩,(R u63 Z3127 63),(R Z4488 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1259,(R Z5864 u48 48),Z1259,Z1259⟩,⟨Z2142,(R Z7123 u108 108),Z2142,Z2142⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z221 65),(R Z4890 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,(R (R Z6188 u18 18) u82 82),Z1401,Z1401⟩,⟨(R u78 Z2394 78),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z483 u12 12),(R (R Z5372 u86 86) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6563 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2673 u36 36),Z7567,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3645⟩,⟨⟨(R u79 Z752 79),Z5693,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1935,(R (R Z6884 u18 18) u82 82),Z1935,Z1935⟩,⟨Z2961,(R Z7764 u118 118),Z2961,Z2961⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4608 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1292,Z6031,Z1292,Z1292⟩,⟨Z2191,Z7160,Z2191,Z2191⟩,Z3202⟩,⟨⟨Z277,(R Z5226 u84 84),Z277,Z277⟩,⟨Z1479,(R (R Z6211 u18 18) u82 82),Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R (R Z7248 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3378⟩,⟨⟨(R u79 Z556 79),Z5509,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1789 u36 36),Z6619,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z7677,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩,⟨⟨Z960,Z5793,Z960,Z960⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R (R Z6912 u18 18) u82 82) u108 108),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3004,(R (R Z7810 u108 108) u118 118),Z3004,Z3004⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4676,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1324,(R Z6096 u118 118),Z1324,Z1324⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z7181 u18 18) u82 82) u104 104),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z343 79),(R Z5290 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1504,(R Z6275 u108 108),Z1504,Z1504⟩,⟨(R u113 Z2537 113),(R (R Z7266 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3525⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z5564,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6672,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R Z7718 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩,⟨⟨Z1064,Z5816,Z1064,Z1064⟩,⟨(R Z2027 u104 104),Z7001,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3056 127),(R Z7829 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨Z141,Z4728,Z141,Z141⟩,⟨Z1371,(R Z6152 u108 108),Z1371,Z1371⟩,⟨Z2348,(R (R Z7199 u18 18) u82 82),Z2348,Z2348⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5336 u48 48) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6504,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R Z5602 u96 96),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1918,(R (R Z6748 u18 18) u82 82),Z1918,Z1918⟩,⟨(R u88 Z2892 88),Z7744,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3816⟩,⟨⟨(R u88 Z1158 88),(R (R Z5839 u48 48) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2104,(R Z7032 u118 118),Z2104,Z2104⟩,Z3108,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4532 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1265,Z5903,Z1265,Z1265⟩,⟨Z2146,Z7131,Z2146,Z2146⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z232 65),(R Z4899 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,(R (R Z6194 u18 18) u82 82),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320⟩,⟨⟨(R u76 Z488 76),(R Z5387 u86 86),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1735 u36 36),Z6580,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2684,Z7640,Z2684,Z2684⟩,Z3663⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z5723 u96 96),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z1939,(R Z6899 u118 118),Z1939,Z1939⟩,⟨Z2976,(R (R Z7777 u104 104) u108 108),Z2976,Z2976⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4628,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1300,Z6063,Z1300,Z1300⟩,⟨Z2231,(R (R Z7165 u108 108) u118 118),Z2231,Z2231⟩,Z3213⟩,⟨⟨(R u78 Z291 78),(R Z5238 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1490,(R (R Z6218 u18 18) u82 82),Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3397⟩,⟨⟨(R u76 Z599 76),(R Z5521 u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u100 Z1799 100),(R Z6632 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2767,(R Z7692 u108 108),Z2767,Z2767⟩,Z3719⟩,⟨⟨(R Z966 u84 84),(R Z5799 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6961,Z1977,Z1977⟩,⟨Z3013,(R Z7815 u118 118),Z3013,Z3013⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4692,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1333,(R (R Z6104 u18 18) u82 82),Z1333,Z1333⟩,⟨Z2318,(R (R (R Z7186 u18 18) u82 82) u118 118),Z2318,Z2318⟩,(R u63 Z3244 63)⟩,⟨⟨Z353,(R (R Z5299 u48 48) u84 84),Z353,Z353⟩,⟨Z1511,Z6328,Z1511,Z1511⟩,⟨(R u49 Z2542 49),(R (R Z7271 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3553⟩,⟨⟨(R u79 Z659 79),Z5574,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1892,(R (R Z6683 u108 108) u118 118),Z1892,Z1892⟩,⟨(R u127 Z2840 127),(R (R Z7725 u108 108) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3771⟩,⟨⟨(R Z1072 u86 86),Z5823,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2034,(R Z7011 u108 108),Z2034,Z2034⟩,⟨(R u127 Z3063 127),(R (R Z7835 u108 108) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4790 u86 86),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1382,(R Z6163 u118 118),Z1382,Z1382⟩,⟨Z2365,(R (R Z7216 u18 18) u82 82),Z2365,Z2365⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5341 u86 86) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1627 u24 24),(R Z6528 u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),(R (R Z7289 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R Z5636 u106 106),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1923,(R (R Z6753 u18 18) u82 82),Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z7750 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3827⟩,⟨⟨(R u88 Z1165 88),(R Z5845 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2122,(R (R Z7041 u18 18) u82 82),Z2122,Z2122⟩,(R Z3118 u108 108),(R Z4456 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4544 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1282,Z5960,Z1282,Z1282⟩,⟨Z2150,(R Z7135 u118 118),Z2150,Z2150⟩,Z3177⟩,⟨⟨(R u65 Z239 65),(R (R Z5195 u84 84) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1430 76),(R (R Z6200 u18 18) u82 82),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7240 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3327⟩,⟨⟨(R u15 Z531 15),(R Z5403 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1751 100),Z6591,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2695 u84 84),(R Z7650 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5737 u96 96) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,(R (R Z6904 u18 18) u82 82),Z1943,Z1943⟩,⟨Z2984,Z7795,Z2984,Z2984⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4648,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1310 u18 18),(R Z6076 u104 104),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2238 u108 108),(R Z7170 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3222⟩,⟨⟨(R u15 Z309 15),(R (R Z5254 u48 48) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1494,(R (R Z6224 u18 18) u82 82),Z1494,Z1494⟩,⟨(R u113 Z2529 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3417⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R (R Z5535 u96 96) u106 106),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u100 Z1847 100),(R Z6652 u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2774,Z7706,Z2774,Z2774⟩,Z3729⟩,⟨⟨Z979,Z5804,Z979,Z979⟩,⟨Z1989,(R Z6980 u118 118),Z1989,Z1989⟩,⟨(R Z3017 u106 106),(R (R Z7821 u104 104) u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R (R Z4240 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1338 u82 82),Z6135,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2329,(R (R Z7191 u18 18) u82 82),Z2329,Z2329⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z377 u24 24),(R (R Z5309 u48 48) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u78 Z1532 78),Z6412,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u49 Z2547 49),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3566⟩,⟨⟨(R u78 Z704 78),(R Z5582 u48 48),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1899,(R Z6695 u118 118),Z1899,Z1899⟩,⟨(R u127 Z2849 127),Z7731,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨Z1085,Z5829,Z1085,Z1085⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z7016 u104 104),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z3086,Z7839,Z3086,Z3086⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4872 u48 48),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1390,(R (R Z6172 u18 18) u82 82),Z1390,Z1390⟩,⟨(R (R Z2374 u14 14) u48 48),(R (R Z7223 u18 18) u82 82),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5352 u86 86) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1631 u24 24),Z6540,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z7345,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u15 Z731 15),(R Z5648 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1927,(R (R (R Z6757 u18 18) u82 82) u104 104),Z1927,Z1927⟩,⟨(R u113 Z2943 113),Z7755,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩,⟨⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5853 u48 48),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2133 u106 106),(R (R Z7047 u18 18) u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3122 u108 108),(R Z4472 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4596 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1287,Z6008,Z1287,Z1287⟩,⟨Z2154,(R (R Z7153 u104 104) u108 108),Z2154,Z2154⟩,Z3197⟩,⟨⟨(R Z268 u14 14),(R (R (R Z5204 u48 48) u84 84) u86 86),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1452,(R (R (R Z6206 u18 18) u82 82) u104 104),Z1452,Z1452⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z7244 u18 18) u82 82),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3355⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5413 u48 48) u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1783,(R Z6611 u108 108),Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R (R Z7668 u104 104) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3692⟩,⟨⟨Z917,(R (R Z5748 u48 48) u96 96),Z917,Z917⟩,⟨Z1959,(R (R Z6908 u18 18) u82 82),Z1959,Z1959⟩,⟨Z2992,(R Z7803 u108 108),Z2992,Z2992⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4660 u48 48) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1317,(R Z6084 u108 108),Z1317,Z1317⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z7177 u18 18) u82 82),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z334 79),(R (R Z5266 u84 84) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1499,(R (R Z6230 u18 18) u82 82),Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R (R Z7262 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3505⟩,⟨⟨(R u15 Z634 15),(R Z5552 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6663,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2778,(R Z7714 u104 104),Z2778,Z2778⟩,Z3739⟩,⟨⟨Z1023,(R Z5811 u48 48),Z1023,Z1023⟩,⟨Z2019,Z6995,Z2019,Z2019⟩,⟨(R u127 Z3045 127),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4716 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R Z6144 u104 104),Z1343,Z1343⟩,⟨Z2343,(R (R (R Z7195 u18 18) u82 82) u104 104),Z2343,Z2343⟩,(R u127 Z3254 127)⟩,⟨⟨(R u88 Z391 88),(R Z5328 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6443 u118 118),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2575 113),(R (R Z7279 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R u78 Z714 78),(R Z5587 u96 96),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1906,(R Z6712 u118 118),Z1906,Z1906⟩,⟨Z2859,Z7740,Z2859,Z2859⟩,Z3810⟩,⟨⟨Z1129,(R Z5833 u48 48),Z1129,Z1129⟩,⟨Z2084,(R Z7021 u104 104),Z2084,Z2084⟩,⟨Z3094,(R Z7851 u118 118),Z3094,Z3094⟩,Z4368⟩⟩,⟨⟨⟨Z194,Z4878,Z194,Z194⟩,⟨Z1395,(R (R Z6182 u18 18) u82 82),Z1395,Z1395⟩,⟨(R u78 Z2384 78),(R (R Z7227 u18 18) u82 82),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u127 Z3291 127)⟩,⟨⟨Z459,(R (R Z5364 u86 86) u96 96),Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6551 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),Z7396,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3639⟩,⟨⟨(R u79 Z748 79),(R Z5662 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1931,(R (R (R Z6762 u18 18) u82 82) u118 118),Z1931,Z1931⟩,⟨(R u113 Z2953 113),(R Z7759 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5857 u48 48),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2138,(R (R Z7052 u18 18) u82 82),Z2138,Z2138⟩,(R u63 Z3128 63),(R Z4498 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4520 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1260,(R Z5865 u48 48),Z1260,Z1260⟩,⟨Z2143,Z7127,Z2143,Z2143⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z225 65),(R Z4894 u48 48),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1403,(R (R Z6190 u18 18) u82 82),Z1403,Z1403⟩,⟨(R Z2395 u106 106),(R (R Z7232 u18 18) u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z484 u14 14),(R (R Z5383 u86 86) u106 106),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1712,(R Z6564 u118 118),Z1712,Z1712⟩,⟨Z2678,(R Z7595 u118 118),Z2678,Z2678⟩,Z3647⟩,⟨⟨(R u79 Z753 79),(R Z5694 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1936,Z6891,Z1936,Z1936⟩,⟨Z2965,Z7765,Z2965,Z2965⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1294,(R (R Z6034 u18 18) u82 82),Z1294,Z1294⟩,⟨Z2212,(R Z7161 u118 118),Z2212,Z2212⟩,Z3203⟩,⟨⟨(R u78 Z282 78),(R (R Z5231 u48 48) u84 84),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1480,(R (R Z6212 u18 18) u82 82),Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R (R Z7249 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380⟩,⟨⟨(R u79 Z557 79),(R Z5510 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1796 100),(R Z6623 u118 118),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2745 113),Z7682,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3704⟩,⟨⟨Z961,Z5794,Z961,Z961⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6914 u18 18) u82 82),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3006,(R Z7811 u108 108),Z3006,Z3006⟩,(R Z4034 u48 48)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4678 u48 48),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1326,Z6100,Z1326,Z1326⟩,⟨Z2295,(R (R Z7182 u18 18) u82 82),Z2295,Z2295⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1505,Z6283,Z1505,Z1505⟩,⟨(R u113 Z2538 113),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3531⟩,⟨⟨(R u79 Z656 79),(R (R Z5568 u48 48) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6675 u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u63 Z2826 63),Z7720,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩,⟨⟨Z1065,(R Z5818 u106 106),Z1065,Z1065⟩,⟨(R Z2028 u104 104),(R Z7007 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3057 127),(R (R Z7830 u104 104) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4284 u86 86)⟩⟩,⟨⟨⟨Z147,Z4732,Z147,Z147⟩,⟨Z1375,Z6155,Z1375,Z1375⟩,⟨Z2353,(R (R (R Z7200 u18 18) u82 82) u118 118),Z2353,Z2353⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z426 1),(R Z5338 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6508 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3614⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (R Z5604 u48 48) u96 96),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1919,(R (R Z6749 u18 18) u82 82),Z1919,Z1919⟩,⟨(R u88 Z2903 88),(R Z7746 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3817⟩,⟨⟨(R u88 Z1159 88),(R Z5840 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2107,(R Z7036 u118 118),Z2107,Z2107⟩,Z3110,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4536 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1267,Z5915,Z1267,Z1267⟩,⟨Z2147,(R Z7132 u108 108),Z2147,Z2147⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z233 65),(R Z4900 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,(R (R Z6195 u18 18) u82 82),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7237 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z5388 u86 86),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R Z1736 u36 36),(R Z6583 u108 108),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2685 100),Z7642,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3665⟩,⟨⟨(R u15 Z766 15),(R (R Z5728 u48 48) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1940,Z6900,Z1940,Z1940⟩,⟨Z2977,Z7786,Z2977,Z2977⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4634 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1301,Z6064,Z1301,Z1301⟩,⟨Z2235,(R Z7166 u108 108),Z2235,Z2235⟩,Z3215⟩,⟨⟨(R Z296 u86 86),(R (R Z5240 u84 84) u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1491,(R (R Z6219 u18 18) u82 82),Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R (R Z7253 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3412⟩,⟨⟨(R u76 Z605 76),(R Z5525 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u100 Z1800 100),(R (R Z6636 u104 104) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2768,Z7693,Z2768,Z2768⟩,Z3722⟩,⟨⟨(R Z967 u84 84),(R Z5800 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1978,Z6972,Z1978,Z1978⟩,⟨(R Z3014 u106 106),Z7816,(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4694 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1335 u82 82),Z6108,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2319,(R (R Z7187 u18 18) u82 82),Z2319,Z2319⟩,(R u63 Z3247 63)⟩,⟨⟨Z366,(R (R Z5303 u48 48) u84 84),Z366,Z366⟩,⟨Z1513,(R Z6332 u108 108),Z1513,Z1513⟩,⟨(R u49 Z2543 49),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3560⟩,⟨⟨(R u79 Z660 79),Z5575,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1893,(R (R Z6684 u108 108) u118 118),Z1893,Z1893⟩,⟨(R u127 Z2841 127),(R Z7726 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩,⟨⟨(R Z1074 u86 86),(R Z5824 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2040,Z7012,Z2040,Z2040⟩,⟨Z3068,(R Z7836 u108 108),Z3068,Z3068⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4795 u48 48) u86 86),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1383,(R Z6164 u118 118),Z1383,Z1383⟩,⟨(R Z2369 u48 48),(R (R Z7219 u18 18) u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3264⟩,⟨⟨(R u65 Z441 65),(R Z5343 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1628 u24 24),Z6532,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u15 Z726 15),Z5638,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1924,(R (R Z6754 u18 18) u82 82),Z1924,Z1924⟩,⟨(R u49 Z2921 49),(R (R Z7752 u104 104) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩,⟨⟨Z1171,(R (R Z5847 u48 48) u106 106),Z1171,Z1171⟩,⟨Z2128,(R (R Z7042 u18 18) u82 82),Z2128,Z2128⟩,Z3119,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4550 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1283,(R (R Z5962 u18 18) u82 82),Z1283,Z1283⟩,⟨Z2151,Z7136,Z2151,Z2151⟩,Z3194⟩,⟨⟨Z244,(R (R Z5196 u84 84) u86 86),Z244,Z244⟩,⟨(R u76 Z1436 76),(R (R Z6202 u18 18) u82 82),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3351⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5404 u48 48) u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1763 u106 106),Z6600,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2700,(R Z7660 u104 104),Z2700,Z2700⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5738 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,(R (R Z6905 u18 18) u82 82),Z1944,Z1944⟩,⟨Z2986,(R (R Z7798 u104 104) u108 108),Z2986,Z2986⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4652 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1312 u18 18),Z6079,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R Z2240 u108 108),(R (R Z7173 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u15 Z320 15),(R (R Z5259 u84 84) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1495,(R (R (R Z6226 u18 18) u82 82) u118 118),Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R (R Z7257 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3418⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R (R Z5538 u48 48) u96 96),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u100 Z1848 100),(R Z6655 u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2775,Z7708,Z2775,Z2775⟩,Z3732⟩,⟨⟨Z980,Z5805,Z980,Z980⟩,⟨Z2001,Z6992,Z2001,Z2001⟩,⟨(R u63 Z3024 63),(R Z7822 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4246 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4710 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1339 u82 82),Z6136,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2330,(R (R Z7192 u18 18) u82 82),Z2330,Z2330⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z378 u24 24),(R Z5315 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1533,(R Z6424 u104 104),Z1533,Z1533⟩,⟨(R u49 Z2549 49),(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3572⟩,⟨⟨(R u78 Z705 78),(R Z5583 u48 48),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1900,(R Z6696 u118 118),Z1900,Z1900⟩,⟨(R u127 Z2850 127),(R Z7732 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3797⟩,⟨⟨Z1086,Z5830,Z1086,Z1086⟩,⟨(R Z2053 u36 36),(R (R Z7017 u104 104) u108 108),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3087,(R Z7842 u118 118),Z3087,Z3087⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4874,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1392,(R (R Z6174 u18 18) u82 82),Z1392,Z1392⟩,⟨(R u78 Z2378 78),(R (R Z7224 u18 18) u82 82),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5356 u86 86) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6544 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7357 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u15 Z732 15),(R (R Z5656 u96 96) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1928,(R (R Z6758 u18 18) u82 82),Z1928,Z1928⟩,⟨(R u113 Z2946 113),Z7756,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3845⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5854,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2134 u106 106),(R (R (R Z7048 u18 18) u82 82) u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R Z3123 u108 108),Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4600,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1288,(R Z6011 u108 108),Z1288,Z1288⟩,⟨Z2155,(R Z7157 u104 104),Z2155,Z2155⟩,Z3198⟩,⟨⟨Z270,(R (R Z5206 u84 84) u86 86),Z270,Z270⟩,⟨Z1470,(R (R (R Z6207 u18 18) u82 82) u104 104),Z1470,Z1470⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R Z7245 u18 18) u82 82),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,Z3357⟩,⟨⟨(R u79 Z550 79),(R (R Z5414 u48 48) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1786 u36 36),(R Z6612 u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),(R Z7670 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3696⟩,⟨⟨Z922,(R (R Z5749 u48 48) u96 96),Z922,Z922⟩,⟨Z1968,(R (R Z6909 u18 18) u82 82),Z1968,Z1968⟩,⟨Z2995,Z7804,Z2995,Z2995⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4664 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1318,Z6087,Z1318,Z1318⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R Z7178 u18 18) u82 82),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z335 79),(R (R Z5281 u48 48) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1500,(R (R Z6231 u18 18) u82 82),Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3510⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z5557,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6667 u118 118),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2779,(R Z7715 u104 104),Z2779,Z2779⟩,Z3741⟩,⟨⟨Z1025,(R Z5812 u48 48),Z1025,Z1025⟩,⟨Z2022,Z6997,Z2022,Z2022⟩,⟨(R u127 Z3049 127),(R (R Z7826 u104 104) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4270 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4718 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1364,Z6147,Z1364,Z1364⟩,⟨Z2344,(R (R Z7196 u18 18) u82 82),Z2344,Z2344⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5329 u86 86) u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6448,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R (R (R Z7281 u18 18) u82 82) u118 118),Z2594,Z2594⟩,Z3591⟩,⟨⟨(R u78 Z715 78),Z5597,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1911,(R (R Z6714 u18 18) u82 82),Z1911,Z1911⟩,⟨Z2871,(R Z7741 u104 104),Z2871,Z2871⟩,Z3811⟩,⟨⟨(R Z1153 u24 24),(R Z5834 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2093,(R Z7025 u118 118),Z2093,Z2093⟩,Z3099,(R Z4396 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4879 u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1396,(R (R Z6183 u18 18) u82 82),Z1396,Z1396⟩,⟨Z2388,(R (R Z7228 u18 18) u82 82),Z2388,Z2388⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R (R Z5366 u86 86) u96 96) u106 106),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6552 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),Z7413,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3641⟩,⟨⟨(R u79 Z749 79),(R Z5676 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1932,(R (R Z6763 u18 18) u82 82),Z1932,Z1932⟩,⟨(R u113 Z2955 113),(R (R Z7761 u108 108) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3859⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5858 u48 48),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2139,Z7058,Z2139,Z2139⟩,(R u63 Z3140 63),(R Z4500 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24845 ok24845)
