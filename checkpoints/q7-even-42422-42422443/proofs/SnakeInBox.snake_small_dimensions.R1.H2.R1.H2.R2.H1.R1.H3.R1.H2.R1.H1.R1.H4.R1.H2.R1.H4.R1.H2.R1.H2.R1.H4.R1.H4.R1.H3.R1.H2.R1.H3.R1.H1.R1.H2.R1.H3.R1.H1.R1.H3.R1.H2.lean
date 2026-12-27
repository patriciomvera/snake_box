import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s27838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212048072720) (lf 57349) (lf 57349)) (node (lf 127005875298439) (lf 819750793317302316) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634058124478226456770) (lf 882810541331480612) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17248952553) (lf 7305757406889440149516) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624270987) (lf 6641530507245635469328) (lf 13624270987) (lf 13624270987)) (node (lf 102816485367955) (lf 864790092823658548) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385285) (lf 127556167467064) (lf 5973385285) (lf 5973385285)) (node (lf 136905775456473) (lf 8560172037099036901396) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161436819) (lf 810733698323644444) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 1080976074177642572) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389304349) (lf 972854491231649800) (lf 8389304349) (lf 8389304349)) (node (lf 3227913) (lf 1044925280483409956) (lf 3227913) (lf 3227913))) (node (node (lf 720662262378037388) (lf 5637505064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705568800) (lf 108864469516296) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642281) (lf 945859281344233480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 1044938474622779448) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 100066497314856) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 109963645501484) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 105014500982822) (lf 112713566560397) (lf 112713566560397)) (node (lf 16309182643) (lf 945832893065330700) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 79170474672144) (lf 86321394720901) (lf 86321394720901)) (node (lf 29140480991253) (lf 1080962874132299828) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748167) (lf 945863686705791044) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 747687701855387684) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 981870486713892892) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260109979) (lf 136352864632952) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 747687700647411720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 846767994779959334) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 918833285130780712) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 1004393985764278284) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664621449416) (lf 134148203872264) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162451) (lf 1098993765584617528) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11074183301) (lf 113260637044780) (lf 11074183301) (lf 11074183301)) (node (lf 1351112876580225036) (lf 119860189937708) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 999912930287337614) (lf 105014769418282) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1117027414004498612) (lf 747678907372978196) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745239183) (lf 900819990696345616) (lf 11745239183) (lf 11745239183)) (node (lf 99517816152213) (lf 100063880314934) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043081) (lf 122609103142986) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056431) (lf 7453286336677250744356) (lf 2056431) (lf 2056431))) (node (node (lf 10738647188) (lf 864776895999770652) (lf 10738647188) (lf 10738647188)) (node (lf 68723570860061) (lf 9150666037728258162766) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 91264834125832) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 972870983906426922) (lf 3244331) (lf 3244331))) (node (node (lf 10805813393) (lf 918839882200645672) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 1099000914021089292) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175161549) (lf 7231862344203410636812) (lf 16175161549) (lf 16175161549)) (node (lf 3178857) (lf 9003056046445689634876) (lf 3178857) (lf 3178857)))) (node (node (node (lf 891803995751956615) (lf 102265521143866) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16174669969) (lf 8043600166933097791534) (lf 16174669969) (lf 16174669969)) (node (lf 102158438002440724053245970) (lf 1004418177570586674) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 891794094777892884) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662170764) (lf 7896134284241535614992) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407757334) (lf 1080973874617516096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868826) (lf 1044957723592818776) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8657969217) (lf 846766895268331556) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 963856087936303132) (lf 14698373275) (lf 14698373275)) (node (lf 105565801365684) (lf 122605479125012) (lf 105565801365684) (lf 105565801365684)) (node (lf 7986815079) (lf 97861903990792) (lf 7986815079) (lf 7986815079)) (node (lf 3211577) (lf 972875381952938034) (lf 3211577) (lf 3211577))) (node (node (lf 88255274378863047984037892) (lf 112158508154920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118760746303684) (lf 1004418175557320724) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194343) (lf 6936741460621285212172) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 972888576092667978) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 783715955829489692) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 819754091852234796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 909832139095752740) (lf 1679437) (lf 1679437)) (node (lf 1990771) (lf 7969840193544191967244) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 702640712344371216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273753084066) (lf 963880283500363828) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610133) (lf 882810542942093372) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956185305) (lf 8560181044298291658772) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182836931262867980292) (lf 109961632088092) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11511308769138242388008) (lf 1117005970708299854) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1827023) (lf 747678904554258440) (lf 1827023) (lf 1827023)) (node (lf 3195149) (lf 8560262117887677497380) (lf 3195149) (lf 3195149))) (node (node (lf 846764701413179532) (lf 136347495268392) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 565315) (lf 14965932040) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 945863679390810120) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293511) (lf 972885277557686328) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 113260637044776) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 102262903357484) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 1004410480183771174) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 8560235083095773691916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 702640716170477700) (lf 810727101253910544) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286613) (lf 1116991671956865076) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 1044942878508122180) (lf 119311441649815) (lf 119311441649815)) (node (lf 1130536563082215610) (lf 8560036937906308562980) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 5838921751) (lf 783712102706954268) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 981896874993287244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 846766893925957640) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 9002893904764476096550) (lf 3522847) (lf 3522847))) (node (node (lf 1826967) (lf 1080962874132037672) (lf 1826967) (lf 1826967)) (node (lf 1026932878649893058) (lf 860290892316508172) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8255266891) (lf 1098997064119549960) (lf 8255266891) (lf 8255266891)) (node (lf 3490135) (lf 7453367414664683094076) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 810743601377476654) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 112155823800364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436465229) (lf 1004410480452206634) (lf 5436465229) (lf 5436465229)) (node (lf 136355885383860) (lf 6936741465019331723284) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 11745222791) (lf 900825488254566416) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460773) (lf 864793391358541882) (lf 134702859460773) (lf 134702859460773)) (node (lf 136354006221000) (lf 1044957722653294666) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023647) (lf 8560090981101837107236) (lf 2023647) (lf 2023647))) (node (node (lf 14496825494) (lf 927851484870721564) (lf 14496825494) (lf 14496825494)) (node (lf 35738221912093) (lf 117656066375764) (lf 35738221912093) (lf 35738221912093)) (node (lf 6778560549) (lf 1098969576328445960) (lf 6778560549) (lf 6778560549)) (node (lf 3457325) (lf 7453331375972059414570) (lf 3457325) (lf 3457325))) (node (node (lf 303139) (lf 105561438289960) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 1004393986301149204) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957100675276) (lf 7969732107153134878732) (lf 131957100675276) (lf 131957100675276)) (node (lf 3309929) (lf 972885277557784644) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188972292462395396) (lf 1080976071694614604) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16107552912) (lf 927851486078681134) (lf 16107552912) (lf 16107552912)) (node (lf 1089988771729391762) (lf 1098983324385181746) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 972858889278521364) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570224147) (lf 963849490866536464) (lf 5570224147) (lf 5570224147)) (node (lf 855784546461073558) (lf 9150503900445091135552) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 745549) (lf 666609712007053320) (lf 745549) (lf 745549)) (node (lf 17248952513) (lf 7453367401470543560740) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 85770229153820) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 122604941836296) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 107756703383560) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 9002857882564526833714) (lf 3350935) (lf 3350935))) (node (node (lf 125356406513826) (lf 113258019799080) (lf 125356406513826) (lf 125356406513826)) (node (lf 1663051) (lf 1044957719029415956) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 9002776796880513089548) (lf 16040943791) (lf 16040943791)) (node (lf 3539321) (lf 972892974139195472) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 89620667334684) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 98961684070444) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996997) (lf 945860936114782244) (lf 5167996997) (lf 5167996997)) (node (lf 16577896691) (lf 882782498147827724) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217707533) (lf 702640715028725776) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 7600977391653600460852) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1044957721713770556) (lf 64327135043605) (lf 64327135043605)) (node (lf 1121531563521933528) (lf 945837291111841812) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 83418980840616371454885892) (lf 1116978477548240924) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 131954818023508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337443484827680) (lf 846758097832804360) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3375377) (lf 8560054953404329705510) (lf 3375377) (lf 3375377))) (node (node (lf 10551816850932691550222) (lf 918829986595848232) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1614019) (lf 127556167467016) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 1044943972181000200) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244363) (lf 945864778902454328) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 136350381572136) (lf 2483134469) (lf 2483134469)) (node (lf 1053944579064422562) (lf 963875879145439276) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028197556295) (lf 122606687223846) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187077582389300) (lf 738671706507608084) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 918820095555379332) (lf 79173159059472) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64325255864341) (lf 927851486615552054) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 1004413780866187334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056879) (lf 765702101975515172) (lf 1056879) (lf 1056879))) (node (node (lf 1761431) (lf 810733703155580956) (lf 1761431) (lf 1761431)) (node (lf 35738222026805) (lf 9150548943038434689100) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892515) (lf 90165322481672) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 8560262118987189125158) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 109963377033256) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 1004411577950584844) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056427) (lf 6936642381429482881036) (lf 2056427) (lf 2056427)) (node (lf 3375457) (lf 7969885255928744820796) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 95668451049518) (lf 4764803079) (lf 4764803079)) (node (lf 16040452267) (lf 113258019799084) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434513) (lf 1099000916034355242) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 9002776801278559600660) (lf 7986667575) (lf 7986667575))) (node (node (lf 9346855575561) (lf 927851484065415184) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675319574692) (lf 918836586887086138) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6107586587) (lf 127550328799295) (lf 6107586587) (lf 6107586587)) (node (lf 8658067577) (lf 891802890870915108) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 918820091528314908) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 1117024657037197396) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241445) (lf 891806189405683720) (lf 15638241445) (lf 15638241445)) (node (lf 3195187) (lf 9002857878166480322602) (lf 3195187) (lf 3195187))) (node (node (lf 1351843) (lf 131954818023464) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 122605479067668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 747674507715854348) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 8560235113882099269700) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2885787659) (lf 119857706909780) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 95665833803822) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 107764957872184) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077785) (lf 7305757411287486660628) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 79173159387152) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 981890277923520576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389353501) (lf 801717702841434120) (lf 8389353501) (lf 8389353501)) (node (lf 3195139) (lf 9002893903664964468772) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 95660598984744) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 122606552645640) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 115454224302088) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 9002920932959310135346) (lf 3473729) (lf 3473729))) (node (node (lf 1368103) (lf 136347495596072) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1004393987374891044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 846753699786588172) (lf 1974385) (lf 1974385)) (node (lf 3416479) (lf 1098997064119550032) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 107212853706780) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 864791188308672556) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 1098983323445657636) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 8560181039900245147660) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017453136196747268) (lf 864770297587630096) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864371) (lf 8043708256622689763380) (lf 64325255864371) (lf 64325255864371)) (node (lf 47834326425623) (lf 909834889686761540) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 8560235087493820203028) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626131) (lf 837755296490553372) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001394393259) (lf 1117010368754810966) (lf 138001394393259) (lf 138001394393259)) (node (lf 827459) (lf 81369229328392) (lf 827459) (lf 827459)) (node (lf 3424531) (lf 91264834273318) (lf 3424531) (lf 3424531))) (node (node (lf 1564833) (lf 819754091852234792) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 1004384090159480844) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 1044946171204288520) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490127) (lf 972888576092618808) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630814725) (lf 100066497314860) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 112163608428588) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322920480632667160590) (lf 1044957720237375526) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 112434676557187076642734132) (lf 9002749779680795328532) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5301723147) (lf 7600869285471334072336) (lf 5301723147) (lf 5301723147)) (node (lf 64324987297813) (lf 918834385179476022) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 1044943978019749958) (lf 5973401685) (lf 5973401685)) (node (lf 2105583) (lf 801730897383931940) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 837755298235498524) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 1080977167783460942) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990819) (lf 1098968476816801800) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 9002812842170206535722) (lf 3211559) (lf 3211559))) (node (node (lf 4362346513) (lf 918836583665713192) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 1004421473555382284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 6125057699778824273932) (lf 16040943787) (lf 16040943787)) (node (lf 3514795) (lf 1044938474622943292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 864793393975787578) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 119855089664044) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716465226540220432) (lf 882810542271004722) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130743) (lf 7748434233061047418900) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389081661512728588) (lf 1117002668415320080) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 102262903570490) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 1004421478253002834) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034801) (lf 1044925280483213348) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 7896134290838605381660) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 981902374833176662) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 1098971775351734280) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 8560235099588448108586) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 112155823800360) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 1004411578487455764) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584210991) (lf 8560036924712169029644) (lf 7584210991) (lf 7584210991)) (node (lf 3539313) (lf 909835981749305414) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10403029131) (lf 13087244372) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 7084387492795500675124) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5704933397) (lf 14965932088) (lf 5704933397) (lf 5704933397)) (node (lf 66527500640313) (lf 8560136008302017871892) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 1080943083728535568) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 981890280205271104) (lf 35737953558569) (lf 35737953558569)) (node (lf 1024077) (lf 891789696731021320) (lf 1024077) (lf 1024077)) (node (lf 3318163) (lf 7748542328248197529636) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 105557411594280) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 12818251784) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 882808885621522440) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 9003056040948131495986) (lf 3178821) (lf 3178821))) (node (node (lf 88859811084653856798556166) (lf 119855089664040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 1004400584444756004) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200673872) (lf 972854491232010252) (lf 1657395039200673872) (lf 1657395039200673872)) (node (lf 3506559) (lf 9003056061838852423768) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 89619862355984) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 837765192095219756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 1004410480049553444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974505) (lf 7453331359479384997900) (lf 1974505) (lf 1974505))) (node (node (lf 11476885643) (lf 7084252365015470014480) (lf 11476885643) (lf 11476885643)) (node (lf 133603213615283) (lf 918844287226576948) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852466261) (lf 127558314950712) (lf 7852466261) (lf 7852466261)) (node (lf 141303956283625) (lf 9002893894868871446548) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 819740897712603164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 113263120121934) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839492371139302883356) (lf 1044912086343319560) (lf 12839492371139302883356) (lf 12839492371139302883356)) (node (lf 3293449) (lf 1098968476817162276) (lf 3293449) (lf 3293449))) (node (node (lf 846764701413228692) (lf 117653515894824) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559201) (lf 111063492804616) (lf 12953559201) (lf 12953559201)) (node (lf 108807751488355205487820840) (lf 972880879511109640) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162439) (lf 1098981670956531768) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 102265520603176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 918836583665713196) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 122606687027238) (lf 13758980237) (lf 13758980237)) (node (lf 9224480056519836713138) (lf 972854491232206860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787525) (lf 1080943082922639376) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412517) (lf 1116991671688134708) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415315) (lf 1004418178778546244) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 6936723459416915230756) (lf 16846250203) (lf 16846250203))) (node (node (lf 810733704834072708) (lf 1116978477548273692) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260044443) (lf 927853679062138956) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 765702099425329160) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 8560136018197622521894) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 927840484519739432) (lf 1826971) (lf 1826971)) (node (lf 97926681115943859833552900) (lf 1004400582834143244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 1044950569250865160) (lf 1925227) (lf 1925227)) (node (lf 3227987) (lf 1044953867785797688) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13221666949) (lf 13086916652) (lf 13221666949) (lf 13221666949)) (node (lf 1351112876580175884) (lf 131954818023468) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1071978770998050958) (lf 122606955462698) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136355885498548) (lf 7748380189865518874644) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 13892722831) (lf 819734302656217104) (lf 13892722831) (lf 13892722831)) (node (lf 134702322573477) (lf 900825491073138746) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384969) (lf 1004418179181199434) (lf 14564384969) (lf 14564384969)) (node (lf 2056415) (lf 801730898994544676) (lf 2056415) (lf 2056415))) (node (node (lf 118757994446996) (lf 9150449837458353291292) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738221977645) (lf 1080977168588996686) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047258149) (lf 945847186716147720) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 1044928579018096682) (lf 3309867) (lf 3309867))) (node (node (lf 12953329821) (lf 927847081589604392) (lf 12953329821) (lf 12953329821)) (node (lf 118210990497927) (lf 860277698713649172) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175112397) (lf 7305649320498383061004) (lf 16175112397) (lf 16175112397)) (node (lf 3211625) (lf 891820483728162884) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740061023700435124228) (lf 107215269298240) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174817425) (lf 864786791604420654) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020455122562727954) (lf 1044940128856637490) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 909808493555810324) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 8043708236831480463376) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 1117002671636545600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331803290) (lf 1099000919121363032) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056833) (lf 7969840206738331500580) (lf 1056833) (lf 1056833))) (node (node (lf 1286173) (lf 981870486714220572) (lf 1286173) (lf 1286173)) (node (lf 105565801365660) (lf 122609103093823) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047274567) (lf 945853783786012680) (lf 7047274567) (lf 7047274567)) (node (lf 3277113) (lf 1044932977064607794) (lf 3277113) (lf 3277113))) (node (node (lf 88255274414891845003001860) (lf 113255335444520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127556839325892) (lf 972882532805312532) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194319) (lf 765688907835981836) (lf 16175194319) (lf 16175194319)) (node (lf 3375481) (lf 1044946171204337738) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 837759151358033948) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 837768490630152236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 1004413778584485924) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852679251) (lf 8560136003903971360780) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 8043483056850111528976) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 981894682009878580) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433477) (lf 1004410481660166204) (lf 7852433477) (lf 7852433477)) (node (lf 9445854497302812360920) (lf 9002902902068126203924) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182981046450943836164) (lf 918820090991149084) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 113263120449614) (lf 1531963) (lf 1531963)) (node (lf 729169) (lf 765693303332175880) (lf 729169) (lf 729169)) (node (lf 3244301) (lf 9002983975657512042532) (lf 3244301) (lf 3244301))) (node (node (lf 270351) (lf 8321859624) (lf 270351) (lf 270351)) (node (lf 581699) (lf 115461539381256) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 1098986069003108360) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342663) (lf 1044942872669356088) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 10939433000) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649227) (lf 109964048203820) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139655) (lf 909832139229970470) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528305913909) (lf 8560262104693537964044) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918813498284261508) (lf 109960826814480) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524332597) (lf 900825490804703286) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804250415255) (lf 1044957722250641476) (lf 135804250415255) (lf 135804250415255)) (node (lf 8658067573) (lf 6567806592340562624548) (lf 8658067573) (lf 8658067573))) (node (node (lf 1237139) (lf 7084360458003596869660) (lf 1237139) (lf 1237139)) (node (lf 9224227824150619963546) (lf 1080976068271833164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 882795691481792520) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 891803991053746214) (lf 3178789) (lf 3178789))) (node (node (lf 1564815) (lf 98964368425000) (lf 1564815) (lf 1564815)) (node (lf 918844288368394372) (lf 1004406080392364044) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8255266859) (lf 1099005860212703240) (lf 8255266859) (lf 8255266859)) (node (lf 3277149) (lf 882808886426894396) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1006706695) (lf 819750800632234030) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 1117004865827602476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523155985) (lf 1004418177033715754) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023543) (lf 7305676346494193844244) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 864770298930003984) (lf 13892706439) (lf 13892706439)) (node (lf 134702859460757) (lf 918844287629230138) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794139) (lf 1099000918181838922) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 9002812838871671652388) (lf 2023615) (lf 2023615))) (node (node (lf 14496825492) (lf 109961632448540) (lf 14496825492) (lf 14496825492)) (node (lf 68723839311917) (lf 1080983764853276756) (lf 68723839311917) (lf 68723839311917)) (node (lf 1908965) (lf 801734195516096520) (lf 1908965) (lf 1908965)) (node (lf 3359023) (lf 846770193803214890) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 112163608428584) (lf 319523) (lf 319523)) (node (lf 127007486173319) (lf 1004396185324437524) (lf 127007486173319) (lf 127007486173319)) (node (lf 16108044492) (lf 8560027917512914272268) (lf 16108044492) (lf 16108044492)) (node (lf 3342697) (lf 1044942872669454404) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1188972292932182022) (lf 113260637093966) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 131954281660560) (lf 109962840408110) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 1099000916571226162) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440295481) (lf 1044916484390191124) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570256915) (lf 981863889644453904) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220161190) (lf 918839885421969472) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1024091) (lf 738667307118723080) (lf 1024091) (lf 1024091)) (node (lf 141303889133760) (lf 882795692287361060) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1946329101) (lf 981870488995971100) (lf 1946329101) (lf 1946329101)) (node (lf 516155) (lf 105013292728328) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 108856349229064) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 882803388868755506) (lf 3375425) (lf 3375425))) (node (node (lf 125355399856260) (lf 117653516222504) (lf 125355399856260) (lf 125355399856260)) (node (lf 50033081294923) (lf 1098983322371915796) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 801717703244398604) (lf 16040911055) (lf 16040911055)) (node (lf 3187075) (lf 1044950569250865232) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 107212853379100) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 981883680853491756) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 1004418176631062564) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 7969876222341210996748) (lf 16846332147) (lf 16846332147))) (node (node (lf 42334217805837) (lf 79167790317584) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286643) (lf 918833285667848244) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 1099000917242314812) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186392) (lf 1044916484390387732) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10182981059645553156100) (lf 85770228793372) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103916399648939) (lf 136352864600148) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 882786895388639240) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 9002812839971183280166) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 927837185984806952) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 127558314950664) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 1098987168514752520) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342667) (lf 972886377069330488) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 10939760680) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 981890277923356716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 43435743043599) (lf 945860936248999974) (lf 43435743043599) (lf 43435743043599)) (node (lf 112434676557187077582258228) (lf 6936714443421567451156) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1171471) (lf 900815592649768976) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 109963377279030) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 122608834707526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889000144529899582) (lf 7969759141945038684196) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12282159251) (lf 819740899725983772) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 981896877275037772) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 945846087204503560) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 9002983976757023670310) (lf 3309861) (lf 3309861))) (node (node (lf 2214830097) (lf 981884780365135912) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 1004413776973873164) (lf 1630279) (lf 1630279)) (node (lf 1925323) (lf 666609716033650700) (lf 1925323) (lf 1925323)) (node (lf 3440993) (lf 8560181066288524214332) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764917767) (lf 107214061338670) (lf 4764917767) (lf 4764917767)) (node (lf 11745419407) (lf 119852807913516) (lf 11745419407) (lf 11745419407)) (node (lf 7583965261) (lf 105015306289202) (lf 7583965261) (lf 7583965261)) (node (lf 16712130803) (lf 801722101290909716) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143082815497) (lf 109960827142160) (lf 18143082815497) (lf 18143082815497)) (node (lf 1098981675319574676) (lf 927843783457488954) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8255135819) (lf 127556167467088) (lf 8255135819) (lf 8255135819)) (node (lf 8658067569) (lf 909817289648832548) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 8043699236229295472668) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810909) (lf 131949717749844) (lf 68723570810909) (lf 68723570810909)) (node (lf 2007269) (lf 909820588183601160) (lf 2007269) (lf 2007269)) (node (lf 3227955) (lf 882798990822244394) (lf 3227955) (lf 3227955))) (node (node (lf 1368227) (lf 136352864600104) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 1004406080929234964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211051) (lf 6936723446222775697420) (lf 7584211051) (lf 7584211051)) (node (lf 3457393) (lf 9002956971651933814852) (lf 3457393) (lf 3457393)))) (node (node (node (lf 5033271307) (lf 119859854393428) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 6863008549512073887796) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 122608700391480) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077753) (lf 7453331363877431509012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 9150566924451595370512) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 1080969471202066496) (lf 35737953558581) (lf 35737953558581)) (node (lf 696397) (lf 76969572139016) (lf 696397) (lf 696397)) (node (lf 3219847) (lf 891802891542118436) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 98959536521256) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 105014500835336) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 118753161838600) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 1098976173398556722) (lf 3506497) (lf 3506497))) (node (node (lf 30239724216359) (lf 8322187304) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 860280998322323492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323209296) (lf 882782497342423052) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3539325) (lf 1099005860212703312) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 10939105320) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 100061195714604) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436448781) (lf 1099000915631702052) (lf 5436448781) (lf 5436448781)) (node (lf 16577880243) (lf 9002902897670079692812) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 109960826781712) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834789) (lf 8855364995867386429492) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104419557713788998) (lf 1004413780731969604) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8255266907) (lf 9002956945263654748180) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537312389) (lf 864776894657429532) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393243) (lf 119860190216282) (lf 138001394393243) (lf 138001394393243)) (node (lf 876647) (lf 945837291111350280) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 972868784883171366) (lf 3178773) (lf 3178773))) (node (node (lf 1826977) (lf 837768490630152232) (lf 1826977) (lf 1826977)) (node (lf 11953940565911115702338) (lf 860277698176778252) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1080992019110461640) (lf 1098989367538040840) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3539279) (lf 118753162035256) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000375941) (lf 102265520603180) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 113263120072748) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717255) (lf 1098983323579875366) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641320629) (lf 747678905762365460) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301985295) (lf 810727103401459728) (lf 5301985295) (lf 5301985295)) (node (lf 103915996995749) (lf 8043708257722201391158) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882133) (lf 1044957722384859206) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105567) (lf 6936777502612443775012) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 9150422815860589019164) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 1117005965339295822) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 765703198936973320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 846770192461004842) (lf 3309863) (lf 3309863))) (node (node (lf 270353) (lf 963872580610506792) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 1044940126306500620) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 6567779557548658819084) (lf 16846250187) (lf 16846250187)) (node (lf 3539297) (lf 1098981670956695612) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 927843788759089210) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 136347764326444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1004410480989077554) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 9002812830075578630164) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512728584) (lf 109960827469840) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 918844288031883328) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 1044957723190165586) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056889) (lf 1098968476816965668) (lf 1056889) (lf 1056889))) (node (node (lf 12550627475) (lf 8043708243428550230044) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665309) (lf 1080983765658763354) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547813) (lf 97860293378056) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 9003056036550084984874) (lf 3424567) (lf 3424567))) (node (node (lf 29140078370853) (lf 963882476215304232) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 1004413777510744084) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960527) (lf 9002758782482003574796) (lf 7449960527) (lf 7449960527)) (node (lf 3277173) (lf 1044943972181082182) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11476770955) (lf 119859854671962) (lf 11476770955) (lf 11476770955)) (node (lf 102816619602099) (lf 837768495059386420) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158341) (lf 115461539381304) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 9002857866071852417044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 1116971880747565072) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 927853686846767180) (lf 66524816023607) (lf 66524816023607)) (node (lf 630813) (lf 909804095508938760) (lf 630813) (lf 630813)) (node (lf 3350935) (lf 8560199067492894195748) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 13422133288) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806208975238779568160) (lf 14965735432) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 891816085010481160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 882808885621522488) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120682653817520134) (lf 131949717749800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455051) (lf 105014366765092) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194345) (lf 1044912086343680012) (lf 16175194345) (lf 16175194345)) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 89620666974236) (lf 286725) (lf 286725)) (node (lf 1035927981531652258) (lf 864786790262095916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058123378647646346) (lf 891817740586237988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105585) (lf 846753701128798220) (lf 2105585) (lf 2105585))) (node (node (lf 13624369291) (lf 900805697044971536) (lf 13624369291) (lf 13624369291)) (node (lf 133603213598867) (lf 927851486481334324) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973385237) (lf 134153237332024) (lf 5973385237) (lf 5973385237)) (node (lf 141303956283609) (lf 891794095449096212) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 837755296490520604) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 981897981886939214) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 1098955282677071880) (lf 1827035) (lf 1827035)) (node (lf 3326217) (lf 8560235096289913225252) (lf 3326217) (lf 3326217))) (node (node (lf 846764701413228684) (lf 119852807585832) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17248559293) (lf 122609103093768) (lf 17248559293) (lf 17248559293)) (node (lf 13282160193960349040680) (lf 1044938474622779400) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211591) (lf 107757508788280) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 105564055535656) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 102260219002924) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758931085) (lf 860290894061338662) (lf 13758931085) (lf 13758931085)) (node (lf 2007157) (lf 1044912086343876620) (lf 2007157) (lf 2007157))) (node (node (lf 112710479126669) (lf 1116971880478474256) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412501) (lf 98964368687156) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748119) (lf 972885284470063172) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 747687703466000420) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 85770228826140) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 8043708269816829296716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 801730896981164040) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 882796791798988838) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 98961684070440) (lf 1237135) (lf 1237135)) (node (lf 125907840344261) (lf 105012756152332) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960523) (lf 1098993765584617480) (lf 7449960523) (lf 7449960523)) (node (lf 3342675) (lf 1098997064119550008) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221798021) (lf 119857706909740) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 136352864600108) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 860290894329774122) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1117027414004498612) (lf 9002758786880050085908) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745222795) (lf 900822189719633936) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 7527136375461634375738) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711885015) (lf 1004421477716131914) (lf 16711885015) (lf 16711885015)) (node (lf 2056383) (lf 7748434241857140441124) (lf 2056383) (lf 2056383))) (node (node (lf 118757994446996) (lf 864776898684125212) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738221977629) (lf 1117005965608026190) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 972868784883023880) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 1098971775351849002) (lf 3391789) (lf 3391789))) (node (node (lf 1319057) (lf 105558753935400) (lf 1319057) (lf 1319057)) (node (lf 127007083520135) (lf 1004392886789505044) (lf 127007083520135) (lf 127007083520135)) (node (lf 131957100675276) (lf 7453223273088327909388) (lf 131957100675276) (lf 131957100675276)) (node (lf 3228009) (lf 909834882237677636) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1188959098322862084) (lf 105564056027200) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12886327440) (lf 9150449847353957941294) (lf 12886327440) (lf 12886327440)) (node (lf 1089990970954113218) (lf 1044957721042681906) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 81369229623316) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 9150512881256066826256) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 109964048695360) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1099005865245966440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018097) (lf 8560136017098110894116) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378253) (lf 1080949679992766492) (lf 1946378253) (lf 1946378253)) (node (lf 103916332548252) (lf 122609640030271) (lf 103916332548252) (lf 103916332548252)) (node (lf 7047274535) (lf 1098976173398310920) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 1098976173398360114) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414894044026257412) (lf 981897974504865832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127557845983430) (lf 1004421474092253204) (lf 127557845983430) (lf 127557845983430)) (node (lf 16175194287) (lf 7969759128750899150860) (lf 16175194287) (lf 16175194287)) (node (lf 3424633) (lf 8560235117180634153034) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780749122306076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 864790088797028396) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436448843) (lf 105014366961700) (lf 5436448843) (lf 5436448843)) (node (lf 7852679219) (lf 9002857861673805905932) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957921293) (lf 8855139796094808195088) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061900174174208146) (lf 1080973873812209716) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5704818709) (lf 122608163618876) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315284712) (lf 8560199058696801173524) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182981059645553156114) (lf 85767544438812) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 33539064487979) (lf 117661166649428) (lf 33539064487979) (lf 33539064487979)) (node (lf 1056849) (lf 801722100888010760) (lf 1056849) (lf 1056849)) (node (lf 3293453) (lf 9003056033251550101540) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 819750793317302312) (lf 221207) (lf 221207)) (node (lf 614467) (lf 122609640030216) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 909835981346619400) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162443) (lf 1098986069003108408) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 119857706909736) (lf 4630585349) (lf 4630585349)) (node (lf 129205167055019) (lf 918839882200645676) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028331806791) (lf 1004413778718703654) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329169461) (lf 9003056020057410568204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918820095555379338) (lf 927820693310373904) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339638464533) (lf 864791189650931766) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1098986074036666436) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566525) (lf 765702100364902436) (lf 8389566525) (lf 8389566525))) (node (node (lf 1237127) (lf 900818891990007836) (lf 1237127) (lf 1237127)) (node (lf 9224227823600260169882) (lf 1117004865827668044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 891802890870751240) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1044926379995037734) (lf 3195173) (lf 3195173))) (node (node (lf 1826959) (lf 837769590141796392) (lf 1826959) (lf 1826959)) (node (lf 8412634141899923931268) (lf 882810539720867852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181262891) (lf 6051198665889813790732) (lf 7181262891) (lf 7181262891)) (node (lf 3293533) (lf 9002893916859104002108) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1543577607) (lf 837765199141748782) (lf 1543577607) (lf 1543577607)) (node (lf 11745452199) (lf 112158508154924) (lf 11745452199) (lf 11745452199)) (node (lf 7583965263) (lf 1044940128319766570) (lf 7583965263) (lf 7583965263)) (node (lf 8121147479) (lf 7748398204264028389396) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 864770301614358544) (lf 13892968591) (lf 13892968591)) (node (lf 134702322458773) (lf 927851486883987514) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107586635) (lf 122609640030288) (lf 6107586635) (lf 6107586635)) (node (lf 1958079) (lf 846766893926121508) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 1080973872201596956) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 1117012562409111636) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 93462246801416) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 7969840210036866383914) (lf 3522863) (lf 3522863))) (node (node (lf 352291) (lf 113263120072744) (lf 352291) (lf 352291)) (node (lf 8486466157489772093634) (lf 1004400583371014164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15705342156) (lf 9002749775282748817420) (lf 15705342156) (lf 15705342156)) (node (lf 3285391) (lf 1098986069003206724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188972292932182020) (lf 113262784577614) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 131954281660560) (lf 918829987132964910) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 105015977410616) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122665) (lf 1098959680723943444) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 1080943082922999824) (lf 5570453523) (lf 5570453523)) (node (lf 1107989974220161174) (lf 927847081992372288) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 745501) (lf 747674506507681800) (lf 745501) (lf 745501)) (node (lf 3162371) (lf 7748515306650433257508) (lf 3162371) (lf 3162371))) (node (node (lf 4093878293) (lf 9150666010240467468316) (lf 4093878293) (lf 4093878293)) (node (lf 516151) (lf 122605478772744) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 111055640920072) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 9002893911361545863218) (lf 3408193) (lf 3408193))) (node (node (lf 1026919682161262724) (lf 119852807913512) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979639883) (lf 1099000914557960212) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 801717704855011340) (lf 16040911023) (lf 16040911023)) (node (lf 3219847) (lf 1098993765584617552) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 981874339434151964) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 1080962874132037676) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167996941) (lf 1044940127917113380) (lf 5167996941) (lf 5167996941)) (node (lf 16443662547) (lf 9002893890470824935436) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000833945388945089052676) (lf 810727101253877776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638579237) (lf 918833288352202804) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 891820491177246788) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410180968664) (lf 1098959680724140052) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10537312403) (lf 810733698323677212) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393267) (lf 13422788692) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 891794094777597960) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 846767993437749286) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 95663149137960) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 134153237331976) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 111056043720712) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359055) (lf 1098987168514752568) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483200005) (lf 95668450738220) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 1116998268757737516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920481182758551566) (lf 1004418176765280294) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 112434528969722038816768052) (lf 7453223277486374420500) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3154255887) (lf 900818891184701456) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299813) (lf 1117002670965456950) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 1004418178912763974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 8560054952304818077732) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 7084387479601361141788) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 1117004866096398412) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 972867685371379720) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 801734195918815274) (lf 3326245) (lf 3326245))) (node (node (lf 4362346525) (lf 1116992771199516712) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 122604942393356) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925291) (lf 8559955859918876213260) (lf 1925291) (lf 1925291)) (node (lf 3473761) (lf 909830484191166524) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4765048839) (lf 981880387217866798) (lf 4765048839) (lf 4765048839)) (node (lf 16040452263) (lf 131948912214060) (lf 16040452263) (lf 16040452263)) (node (lf 5436448785) (lf 122607492333618) (lf 5436448785) (lf 5436448785)) (node (lf 16712130791) (lf 6936777493816350752788) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361882121) (lf 981894679593959440) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098977826827436180) (lf 981886979388637242) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6107521051) (lf 127558314950736) (lf 6107521051) (lf 6107521051)) (node (lf 1056893) (lf 90165322645540) (lf 1056893) (lf 1056893))) (node (node (lf 10537361547) (lf 918820094212669468) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 136347764326484) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876165) (lf 945849385739436040) (lf 1876165) (lf 1876165)) (node (lf 3277107) (lf 1044928579018293290) (lf 3277107) (lf 3277107))) (node (node (lf 1400995) (lf 13422788648) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 882810540257738772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 747674509326467084) (lf 7584211047) (lf 7584211047)) (node (lf 3482023) (lf 9002983993249698086980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033517067) (lf 131952334995540) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 7084369478396991160372) (lf 32439284424723) (lf 32439284424723)) (node (lf 5704933445) (lf 122608834625592) (lf 5704933445) (lf 5704933445)) (node (lf 66528305946681) (lf 846758099175309332) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 981863891926204432) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 1116998268757901376) (lf 31339772813353) (lf 31339772813353)) (node (lf 1024085) (lf 846753699786227720) (lf 1024085) (lf 1024085)) (node (lf 3285391) (lf 8560181053094384680996) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186389) (lf 100059182366760) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 105014769303560) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 127550328602632) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 9002956961756329164850) (lf 3522881) (lf 3522881))) (node (node (lf 30239724199943) (lf 1117010363385823272) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 1004396186398179364) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657386792662138960) (lf 891789696731381772) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3359103) (lf 9002984000946279481426) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335435) (lf 95668450738216) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 1116992771199516716) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167947789) (lf 860280998456541222) (lf 5167947789) (lf 5167947789)) (node (lf 16846315731) (lf 909804095912099852) (lf 16846315731) (lf 16846315731))) (node (node (lf 112709673787531) (lf 918813493921382416) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661834773) (lf 927840487606960180) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419557713788950) (lf 107764957970500) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8255135803) (lf 9003056024455457079316) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147990677) (lf 109961632120860) (lf 12147990677) (lf 12147990677)) (node (lf 102816351084699) (lf 1117024662405972080) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 1044916484389896200) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 1044926379994841126) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 864790088797028392) (lf 1269911) (lf 1269911)) (node (lf 11953868503918561476612) (lf 1004392886252634124) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1117020816129425608) (lf 115454224498696) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211601) (lf 127550328799288) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 105564055535660) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898317) (lf 13422460972) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 860285396771553322) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205941) (lf 6936723450620822208532) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956875) (lf 8855247882485865283600) (lf 9731956875) (lf 9731956875)) (node (lf 103915996995733) (lf 981884780365381686) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901719) (lf 1098987173548294214) (lf 8120901719) (lf 8120901719)) (node (lf 2105535) (lf 7231925407792333471780) (lf 2105535) (lf 2105535))) (node (node (lf 14563860629) (lf 837755300919853084) (lf 14563860629) (lf 14563860629)) (node (lf 33539064438813) (lf 113258019848270) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 91263223513096) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 882798990016839722) (lf 3326247) (lf 3326247))) (node (node (lf 532513) (lf 102262903357480) (lf 532513) (lf 532513)) (node (lf 127007486189767) (lf 1044957718492545036) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250155) (lf 738667308461096972) (lf 16846250155) (lf 16846250155)) (node (lf 3162467) (lf 8560262131081817030716) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355901063) (lf 102265520816186) (lf 13355901063) (lf 13355901063)) (node (lf 12953444497) (lf 6715425586424339398702) (lf 12953444497) (lf 12953444497)) (node (lf 50033618231379) (lf 891817741525762098) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 846758097833099284) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 918813494458548240) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 927851487286640704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868874) (lf 1098993770618060882) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658034753) (lf 7305757420083579682852) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 8855364982673246896156) (lf 14698111123) (lf 14698111123)) (node (lf 106115557138589) (lf 1117012562677792858) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369543845) (lf 891810587452260360) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 846774590507515954) (lf 3506487) (lf 3506487))) (node (node (lf 88253503491431971867082756) (lf 981896874993221672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107668906181) (lf 122605479264276) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449731119) (lf 6567806579146423091212) (lf 7449731119) (lf 7449731119)) (node (lf 3309941) (lf 1098987168514834502) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13624254603) (lf 702640709391581200) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 900825490670485556) (lf 100617462112403) (lf 100617462112403)) (node (lf 46734814781461) (lf 122609640030264) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554793) (lf 882786896194338836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 85764860084252) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 112163608494156) (lf 66524279136297) (lf 66524279136297)) (node (lf 1024029) (lf 76971182751752) (lf 1024029) (lf 1024029)) (node (lf 3178761) (lf 9002920925262728740900) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 112155286667304) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601592) (lf 107764957872136) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 909830483788398600) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 103359462211640) (lf 3260741) (lf 3260741))) (node (node (lf 100617059360903) (lf 136347764326440) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410282221707) (lf 122606552809508) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974511) (lf 1098955282677432332) (lf 1974511) (lf 1974511)) (lf 89619861667856))))) (node (node (node (node (node (lf 548869) (lf 89620667007004) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 95663149137964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 1004411579561197604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 7748479264659274694668) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624500363) (lf 7600761199080276983824) (lf 13624500363) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 109963243061300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610181) (lf 134155384815672) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641238745) (lf 7748524305053594992660) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46732801187861) (lf 864776894657396764) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511308765289750364200) (lf 1080977173689270350) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827031) (lf 738671705165299720) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 9002956954059747770404) (lf 3178765) (lf 3178765))) (node (node (lf 846763051944411276) (lf 131948911886376) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151776) (lf 12818448392) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 107757508788232) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227975) (lf 945863679390810168) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 13423108136) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1116994970222805036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 882810541465698342) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727597867093) (lf 1098955282677628940) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112710479093893) (lf 79173159026704) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538930286629) (lf 981883683135504436) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 1004421477313478724) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 7969741127546529169444) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691175955) (lf 6715398554930970476572) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 963882476215369804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 90163711868936) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 7748515307749944885286) (lf 3490079) (lf 3490079))) (node (node (lf 1564823) (lf 981883680853491752) (lf 1564823) (lf 1564823)) (node (lf 112713432342661) (lf 122604942196748) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960491) (lf 1044953867785797640) (lf 7449960491) (lf 7449960491)) (node (lf 3424599) (lf 1099005860212703288) (lf 3424599) (lf 3424599)))) (node (node (node (lf 882795696851353733) (lf 10939760684) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 61026049810471) (lf 13422788652) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 882810541734133802) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 134706416615604) (lf 765693304271880212) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892706443) (lf 837748701165731856) (lf 13892706443) (lf 13892706443)) (node (lf 103915996881045) (lf 9150449853951027707962) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885001) (lf 1044946177043005514) (lf 16711885001) (lf 16711885001)) (node (lf 2023663) (lf 7969795170742057713700) (lf 2023663) (lf 2023663))) (node (node (lf 14496743572) (lf 918844285615964188) (lf 14496743572) (lf 14496743572)) (node (lf 68723839311925) (lf 981902372551442516) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564517) (lf 1044926379994693640) (lf 7852564517) (lf 7852564517)) (node (lf 3440941) (lf 7305757423382114566186) (lf 3440941) (lf 3440941))) (node (node (lf 1581217) (lf 1116998268757737512) (lf 1581217) (lf 1581217)) (node (lf 127008023109831) (lf 860278798225293332) (lf 127008023109831) (lf 127008023109831)) (node (lf 16108044516) (lf 738667310071709708) (lf 16108044516) (lf 16108044516)) (node (lf 3260777) (lf 945863679390908484) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9740061023700435124228) (lf 112163272949836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16107700398) (lf 918844286823923758) (lf 16107700398) (lf 16107700398)) (node (lf 981902380672499858) (lf 1098976173398417458) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 945837291111645204) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 927820696397660176) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 918839882737614912) (lf 135801968320663) (lf 135801968320663)) (node (lf 745557) (lf 1099005867393450088) (lf 745557) (lf 745557)) (node (lf 17249018049) (lf 9002857874867945439268) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830093) (lf 1116978477548601372) (lf 2214830093) (lf 2214830093)) (node (lf 105565801316508) (lf 105012755791880) (lf 105565801316508) (lf 105565801316508)) (node (lf 6912794663) (lf 103358120001544) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 846774591849726002) (lf 3391803) (lf 3391803))) (node (node (lf 98967120789636) (lf 1080977167783411752) (lf 98967120789636) (lf 98967120789636)) (node (lf 127557845983428) (lf 1044940126843371540) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040943823) (lf 8560054939110678544396) (lf 16040943823) (lf 16040943823)) (node (lf 3449251) (lf 9003056054142271029322) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 927831143905607708) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 109963242799148) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 122606553006116) (lf 44535388921869) (lf 44535388921869)) (node (lf 7718199347) (lf 7453367388276404027404) (lf 7718199347) (lf 7718199347))) (node (node (lf 42333143965709) (lf 9150287701274697891856) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 109963243388980) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433429) (lf 1004418178241675324) (lf 7852433429) (lf 7852433429)) (node (lf 1153058410315284696) (lf 9002920916466635718676) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10182981059645083369476) (lf 981870486713860124) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124558541550665754) (lf 119860189937748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 663585) (lf 81367618715656) (lf 663585) (lf 663585)) (node (lf 3326221) (lf 6936741474914936373286) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 109962840096808) (lf 221199) (lf 221199)) (node (lf 680003) (lf 122610042732552) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 945864778902454280) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195211) (lf 108857020432440) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 131952334995496) (lf 1409392645) (lf 1409392645)) (node (lf 837765199679471754) (lf 105558753935404) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523106831) (lf 105014501179430) (lf 44535523106831) (lf 44535523106831)) (node (lf 112434676557187077582389332) (lf 6567779561946705330196) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 918820095354028164) (lf 79170474704912) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864357) (lf 9150449851752004452406) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 1099000917779185732) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619388) (lf 6936741473815424745508) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1499287) (lf 7600869292068403839004) (lf 1499287) (lf 1499287)) (node (lf 1548349) (lf 112158508220492) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 909817289648668680) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 9002956955159259398182) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627507527822) (lf 864791188308672552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026930679425286276) (lf 1004410478438940684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958123) (lf 666609714423037964) (lf 1958123) (lf 1958123)) (node (lf 3318163) (lf 891816085681651772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 864786796906020910) (lf 2617319431) (lf 2617319431)) (node (lf 11745452175) (lf 113255335444524) (lf 11745452175) (lf 11745452175)) (node (lf 5436465169) (lf 1044957720505810986) (lf 5436465169) (lf 5436465169)) (node (lf 8121147447) (lf 8560054943508725055508) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 918844284810657808) (lf 1187857) (lf 1187857)) (node (lf 846776247694688404) (lf 109963646042170) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8255135827) (lf 122610042732624) (lf 8255135827) (lf 8255135827)) (node (lf 9445859000902036996286) (lf 882795691481956388) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 109961632776220) (lf 3959660571) (lf 3959660571)) (node (lf 33538661785629) (lf 119855089664084) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241477) (lf 846770192460890120) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 8560136020396645777450) (lf 3162419) (lf 3162419))) (node (node (lf 417827) (lf 13422460968) (lf 417827) (lf 417827)) (node (lf 7896134315035445444742) (lf 105013293023252) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16107995340) (lf 6272640659568023879692) (lf 16107995340) (lf 16107995340)) (node (lf 3375473) (lf 7969939303522319876164) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1138699) (lf 113260637421646) (lf 1138699) (lf 1138699)) (node (lf 16107700368) (lf 1116988373153251374) (lf 16107700368) (lf 16107700368)) (node (lf 5973385299) (lf 122608163455032) (lf 5973385299) (lf 5973385299)) (node (lf 70926621122617) (lf 7231970434992514236436) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 82814444134824463330082835) (lf 1116971880478834704) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220062870) (lf 927847084676726848) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389353557) (lf 765688905285599240) (lf 8389353557) (lf 8389353557)) (node (lf 3187075) (lf 8560172045895129923620) (lf 3187075) (lf 3187075))) (node (node (lf 4093878285) (lf 1116978477817331740) (lf 4093878285) (lf 4093878285)) (node (lf 516143) (lf 105014366601224) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 5369167880) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 9002902918560800620594) (lf 3440961) (lf 3440961))) (node (node (lf 1026919682161262724) (lf 131948912214056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233317385855918146) (lf 860278799299035172) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040714415) (lf 9002812825677532119052) (lf 16040714415) (lf 16040714415)) (node (lf 3375485) (lf 1044953867785797712) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 89620667662364) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 98964368425004) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448837) (lf 1044957720103157796) (lf 5436448837) (lf 5436448837)) (node (lf 16443662515) (lf 891789697402585100) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000834017446539126980612) (lf 819734300642836496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 927840484922605620) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003847) (lf 1004411581708681284) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 7969939277134040809492) (lf 2056315) (lf 2056315))) (node (node (lf 12147925139) (lf 819740897712635932) (lf 12147925139) (lf 12147925139)) (node (lf 103916399583387) (lf 981902379933450326) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 909808493555515400) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 882796790993584166) (lf 3522833) (lf 3522833))) (node (node (lf 1319055) (lf 95665833492520) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 134155384815624) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063176) (lf 945866977925742600) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457359) (lf 111056043720760) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 98960543219756) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 105561438289964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920481182758518798) (lf 1044940128051331110) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 112434676543674628493180980) (lf 738671708118220820) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301739535) (lf 7527082309176361648144) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299797) (lf 109963377606710) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777753) (lf 1004421477447696454) (lf 1777753) (lf 1777753)) (node (lf 2105591) (lf 9002776810074652622884) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 900822190524940316) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 981897974504915022) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 1044925280483049480) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 801734197529428010) (lf 3162407) (lf 3162407))) (node (node (lf 270365) (lf 100063880069160) (lf 270365) (lf 270365)) (node (lf 12027736546106338197510) (lf 1004418175020449804) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 9002677717688710758412) (lf 16040943819) (lf 16040943819)) (node (lf 3490145) (lf 8560199080687033729084) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 95668451377198) (lf 11208351879) (lf 11208351879)) (node (lf 16040452239) (lf 8322187308) (lf 16040452239) (lf 16040452239)) (node (lf 7583965201) (lf 860290894866645042) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 801722102901522452) (lf 16712130775) (lf 16712130775))) (node (node (lf 44532435656713) (lf 1080973871396290576) (lf 44532435656713) (lf 44532435656713)) (node (lf 1098981675319459988) (lf 1080966172667183162) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 138003407855819) (lf 134155384815696) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 972867685371543588) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 927827290783072284) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187765) (lf 9150566962934502342742) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876133) (lf 1044928579017981960) (lf 1876133) (lf 1876133)) (node (lf 3309875) (lf 1098971775352045610) (lf 3309875) (lf 3309875))) (node (node (lf 1466531) (lf 927853678659469352) (lf 1466531) (lf 1466531)) (node (lf 119310502125765) (lf 1004410478975811604) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211023) (lf 7969741114352389636108) (lf 7584211023) (lf 7584211023)) (node (lf 3506545) (lf 9003056050843736145988) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9597722763) (lf 131954482479188) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 900819993112264756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433491) (lf 122609103093816) (lf 7852433491) (lf 7852433491)) (node (lf 70926621024313) (lf 7748479269057321205780) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14161191059) (lf 9150666003643397701648) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 105561438453824) (lf 66524279136309) (lf 66524279136309)) (node (lf 696349) (lf 882782497342062600) (lf 696349) (lf 696349)) (node (lf 3293443) (lf 909817290051633188) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186381) (lf 102258474057768) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 105015306240008) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 134148203675656) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 9002983983354093436978) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 1117012562409111592) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 860285396368900132) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200723024) (lf 76971183112204) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3383707) (lf 9003056058540317540434) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597579) (lf 98966985670696) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 864793387331960876) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980293) (lf 860285396503117862) (lf 13758980293) (lf 13758980293)) (node (lf 16846315699) (lf 9002920912068589207564) (lf 16846315699) (lf 16846315699))) (node (node (lf 112710479093899) (lf 927820693310341136) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325524299827) (lf 981883680853753908) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104419557713690646) (lf 122608700489796) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846315739) (lf 6272640672762163413028) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925125) (lf 85767544471580) (lf 12147925125) (lf 12147925125)) (node (lf 138001260109995) (lf 131954818121840) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 1098959680723648520) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 1098969576328593446) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 109963242799144) (lf 1269903) (lf 1269903)) (node (lf 11953940561512599404548) (lf 860278797688422412) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465800) (lf 127550328799240) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3244369) (lf 134148203872312) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 13422321708) (lf 13221601413) (lf 13221601413)) (node (lf 33538124849165) (lf 117661166649388) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978770998051014) (lf 1004400584847409194) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136355885498596) (lf 7231871355800711905300) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9731956871) (lf 810727106085814288) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460787) (lf 1116992771199762486) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901717) (lf 1099000917913403462) (lf 8120901717) (lf 8120901717)) (node (lf 2056439) (lf 7305712384087305895972) (lf 2056439) (lf 2056439))) (node (node (lf 14563942549) (lf 900825489059872796) (lf 14563942549) (lf 14563942549)) (node (lf 68723570860077) (lf 981897976786665550) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852597349) (lf 846767993437601800) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 93463857528874) (lf 3162411) (lf 3162411))) (node (node (lf 1319069) (lf 109964048203816) (lf 1319069) (lf 1319069)) (node (lf 113812943986823) (lf 1098983321835044876) (lf 113812943986823) (lf 113812943986823)) (node (lf 15772246187) (lf 6936714439023520940044) (lf 15772246187) (lf 15772246187)) (node (lf 3195235) (lf 9002983988851651575868) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13356032135) (lf 107214866645050) (lf 13356032135) (lf 13356032135)) (node (lf 16174817455) (lf 810743596075876398) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020456222141603906) (lf 1004413779524010034) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 882786895388934164) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 927820693713305616) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 109964048367680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999919527894007962) (lf 1099000918718709842) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056881) (lf 7453331372673524531236) (lf 1056881) (lf 1056881))) (node (node (lf 14698111115) (lf 927827293467426844) (lf 14698111115) (lf 14698111115)) (node (lf 864795044787683484) (lf 1117024657305698416) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892455) (lf 909824986230177800) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 97861904039986) (lf 3178809) (lf 3178809))) (node (node (lf 88255274414894044227608610) (lf 1117004865827602472) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1044953874296258756) (lf 945860935041040404) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175194347) (lf 765688906225369100) (lf 16175194347) (lf 16175194347)) (node (lf 3342709) (lf 8560235114981610897478) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11476787339) (lf 702640709660016656) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 7527136372163099492404) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158293) (lf 122610042732600) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 7748515297854340235284) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161240211) (lf 783712100156768284) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542185) (lf 981896882375311436) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389304397) (lf 945832893064773640) (lf 8389304397) (lf 8389304397)) (node (lf 3211529) (lf 945846087204864036) (lf 3211529) (lf 3211529))) (node (node (lf 6936696433977169445004) (lf 113254932512808) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601568) (lf 122608700391432) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 103359462211592) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293509) (lf 972880879511109688) (lf 3293509) (lf 3293509))) (node (node (lf 127005875364007) (lf 810743593928343596) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 860290893927120932) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 7231970430594467725324) (lf 16175194345) (lf 16175194345)) (lf 89619862028304))))))
set_option maxRecDepth 524288 in
private def p27838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42f60df8140a1770cf41a48ac6a1730e5c07b8468a16f0e5c23450b58aae07aa859c56300a2161c858c069215f1f24381c7af0e0542b60e28148a15704bc1774e1f9c36387c2158e26a153074c2b7820486570dcc19550a782ae0612852c5bf010e08d22f6c5410b0d17a62f685e90a750e761c4839c845307340388228928f233c4a3808d1471428e2a083a091e723cc44784f111f5428635f86b50d2512c609884b0a13f0dcc3098617065942760c9909b833a050a84cc1cd00ea08a20f7c1d103dd1dfe3d7877ea12f064c0ce814883db157402281eca12b1c7408750938f5e1c7a0f3c03d03cd07be01e81eea123154c32047c3871210740b590510f86423e3c087218ed21c82846c04503d5422e24784791b494226296852f0d51421e29285270d512abe2bc8aae86ff1b541b481bd06960dfa840c1d1059a4202842c3930a12141c1ea508380ea089a3a7c7eb0e9d420602081eca0ff07140a5c0c301c1051e0a38195029541f6080846c85bf0db416f4065805a0e7c032907b8d2a1dea82ac36920a941e6016839ea0ef0e4c02c80cd07a9081e0e9805f04aa081a83ac76b0e971fdc3a55073833206ac07047238fe21c8a838c1c7206f04c40a440b1a06e1e52056c0ad002202c2837c1d3040d41b603e8402955f074c55744438a120334221506b80fa1012831c54b20c316cc2e4505f8ee61ede3dc87b6a0b7154482bc03d03d541560de8380a0a700ec07880229f3304bc0e381489f271a740a8830e9f130dcc35285df0d9d3d8628283730d4e1b3a0c4c62102020a2a0c3c187032606223e1c2a50922039408847838a86078a39bc56700aa0ee237fc1c501c11bce03386ef8e5a1a563f686fe83c3078482a464981ea0ebe01d817d0245078629e852b0a4e154c7d28d7320a60ebc7cc838d0aae3b5c0e4821d03c23c6c2b2804f0aaa3e2482d86ef0e6e07ec16c869503c60a4415c82a31cd219247b046958e5a1bcc37f87c30d291be6028806883c315546b985571dae08740e490530aa63e9429e852b0a4e3e243c186f903c60a4415c82b5054639a47bf8f6101ea0a34145831302763d040f08df902fa05240e383668df335cc7c49053075e3e641c6853d0e661be43bf8411073d1e0e2be85290a46415c6b98f890aae3b5c10e9053075e3e641c685531f4a14f47c9856320b61bbc3c1505b83921cac3bc87c103c60e8431585868f0735cc7c9805120a60ebc7cc838d0f06409c2158f9aa0af017c1f383d28d2b072c2b28217009e07e403390630b091a4634a86b70d21414e016802b20c23e221d7c3af0712417a1d7d05f20a6154c7d285290a4a415c3bf86f90e660ebc20285571ae6154c7d2853d0a56149c76b81c9043a078c211829105720ad41518df91cd23dfc7b081e101ea0a341898f40875f154c7d28d7320ae1dec37986ff0732416c1fb8557075e087476b43af9ae615f42118df91f360f9c06a80670a52148c0248051075d416e2a98fa509160e642be8f9b07ce105c57e50578a7a122c1d050538a7a15547c4905720b6414a82bcd7300fa37e401380871e82415c29e877f0df21ccc2ab8ed720d30874803505b883a104482d5067837e0512832c0a902e605e40d75063848a033c2f88268a0c3157476b505f8aaa3e2282ec52b0a4a08ca82dcf9900fa37e282cc66302760bb282bc23b0aae3b5a82ac54b1f451e363c687eb0ef10ebe1e88f92803f007c00883ae83c300cc0e6823b0a920782829c389073e00b46b950518a8a00dc24883a28c0318042fd86cea09f11fc0738110a09b044438ec7310d071f3438e467d8cfa1a0c367504b807e0eb2824c55103d1411e03d80a8a08b1a0434486cea0870e542df80870805410672e82c91cd940fe16482bb1cb540f61c883dd075d03ce03d824d046503c607980f1035d40b62b280050b0e1e268168736800f158c3c48006888717bc221503b8a1217bc22343ab87220eaa807c1d7058a403a81cc12f02811cf628484428df71bec39e50378fee1f3a81ac7eb0f1940ce1c883b0a0631bbc3c14005800a00042b281f8a05f1e0c816c7eb0f8140761c8901c8e7f1fac39f47898f12161c37c87c8a0571e143c75029826206ba003c0070002409e2b183b6a04b161c3aac6f30f851bd637a8754a047009c0168e108f0b1bcc3c247a38f221f843d150218aa207aa80fc391075d1ce63f68738a03b15641d8501b83a2079a80cc0f5024507ae0e881ea8ea71fac39b47418ea61f843a0501783a207ba80ac5650b0d404e07b81228e271ed42e7c7d50e2504d609a81390045172e2e785250b9504ce09b813300454046096812b00452abe02f8208938f14141fb8442936b0da41bf464981ea0a2a321c6490a4e190a4d7c9af06020bcc17f89b4935f26bc55782f5138d26be17b8303135d403e07a8617051540360df812f0291402e0aa8159080940260cb819f0309401e0e481e09ebb401c8048f5ca00340048058293054e3b0a805cf67052a3b82804d0091dce0a547b45007a00e0aac14982a71d95402614c82af1d753d767ae9007a00e0a7c15a8eb8a00f3b6c14d8f649ebb3b347ae82a31f05401622b88cea007115446b50019ebe3b5414d8f7c9fff015c02d81ae9ff700fc7fd4ffd8076048a6d6cffd1ffe009c0158dac9fff3ff4683803119d13ff6014802f006a33aa7fdc4210761) (ReplayFast.packedGroup 6 0x3828adc0c30bc60eec222513386e644ca8accdab1a72086c6bb51478386451a8abc5bf0e7945562ba83d2a2a72abc1f2515182c20ca28a7c5250a6619128a6c55b03d1441e119822f0b7e441a82ed01b03d2004482e514b837e060a8a4c3bf0889451e3748386a2471c4c8915145816e03628a1c5f104d9450688b83a0a27f175c05b8716a27b04c425a415382a60554011513b8c2a42e289cc7cf0bed44de36b834b22351e563ca8434a26b196c36751338d420ca4898c61b0d9d44be2ee8248a25b070c853512b8082405a894c587224f1d5439647b78ee61edc2885125816a176438b5123816a0362890c0410281053e0a786990621447e2da8230a23b156480f50298a0e40a288dc1b9012243ba882c11b220943e60ac90f8a11b42342fb5119807e0eaa88bc7350f0144563898510a2271d2c3885111834a0502887c6a709c944363288129093d442e09782eca157175c8555109816a43be4da90ef01b10a16350815b050a0cb2883c16109c5441608a8022a20715bc83751018aaa0ea287fc15909c543f62bc83d2a1f7067c07050f987ee138a87bc0a50382052a87ac3fb011143ce1fb8442a1e30fdc2fcc1610d4e138a2fac5f90d6217d2877c7150ee543b64da82430e921dc2872c6e3136942ae05b8434a147030c4e3508d8fae1442841c55703d11f5e3db87d6a0f3177412550658bae17ca81fc4131dd5409e0d28148955302940c04aa3a19606023f5c7eb15511fee03f80870e791fe62a585988fef0644394471781b217dc38b87d88feb178c22247f18a8a43923f6c54b21751fae27a8aa28fcf0eec25947e18202188414647db801e006409147d5807641923e9c375215501961c480648f9b00b485147c383a642323dcc38920f11ebe01b87c28f3316b484147838716409a3bbc1c90f050e06163903e81e7075407941dd839207721b4c369070109261b78248844f073411343b587160ed21dcc38b07710b861b682e083f7072c0fd41f9839607e2125c36f04950fce1c683f285bb0db416e41e38392078a0efc1c903bd07960e481e484f3073c13c437d86d20df21bdc36906f50e7e1c4839e87370e241cd43a387120e8a230c38f08c10ede1c583b688bf0e3c22f47198eee1c623bac7770ee91d363bb874c8e2f1ddc38b41918f7206423b4c7b90f311c563dc87148e6b1da439a470f8ed21c3a382c7690e0900363d7800c8f5b1ebc3d6470d8f5e1c323dfc7d50fa51e5e3ea87968e931f543a440ef8fce03ba3d3c7e70f4d1d9e3f887668e8b1fc43a247278fee1c9a37bc7f70ded1e563fb87948ecb1fdc3b247598fee1d623dec7cd0fb51eae3e687aa8ec71f343b1479f8fc21e7a3c8c7e10f211c2e3f0870a8f3b1fb43ce47618fda1d82392c7eb0e491bb63f586ec8f431fac3d046b38ff61aca394c7f90d651c9e3fa86b28a431efc29047258f7a14820c8c72703211c6639481908def1c940c840ef8e3203ba006c6f700191bc6378800c8ddb1bb400650eb808640ca187c36b061d0c461b5831087e30e341f843f5871a0fd21f7c38d07dd118e1c78462849f075412743b187220ec2258c5070961430e1cb90c283cf07440f350558dc6415284cc5ad213141f6310907ca0d70e548355051871241427c9c36b1f2541260e89048a0db0e54836473787161cda825c391209540f62a7903c84b70ddc12d41e983a207a2223c509088d08be0ea822e84670754119423183aa08c27fdc3951ff50eb61c883ac89bb141426e43a987220ea2203c395080d10061ca840088831424220443f8a1210fa222c50908890bae1ba82ea85df0dd417742f186ea0bc2232c39708c90cb61b9832c864f0dcc193432586e60c92104c1d3041108160e982048417074c105423583aa08d2143c1d7050d0a2e0eb828a88db0e5c2364467872e119a101c1d304050f4e1c983d2896b141c25a44b38a0e12ca174c37505d10bb61ba82ec851f075c147428983ae0a22146c1d7051908de0ea823687ab0e4c1ea43d187260f421e6c39307990f3e1c983ce88070e542014405872a1012235c39708d50e1e1b88386938f178c4e344e58a0a1392270c50509c1137e28284de89c71414271500b872a402a86fc39321bd3cbe2618f2ea1d3155c82b50c1872e4302852c1d5214942062ad908083db07440f6418983ae062282cc37520b14076021901c840f15e410350e782ea06ba847d08f07411c7e3d7871f021d1ea63dc87a88eb71f9c3ad50e58c6a0e843eec77f0fb93ca607289429c7f38fc794424f849e01fc11950e3a1261f72870c5770ade1a3286fc05f0af20f52793c0c9018a008a1d0c3890741390e1ba8659025e0bb2234c39708d138fe71f8e4309223c9a71fc47f08f638fa797c1311e5d43760e8856f2042003c10450db892211fc7e850d98a96167286bc1c50281435628384c8a1a715bc2ce50d18bc2177c29d50cf86ea04bc17450cd8f661f963f387e4a17715bc2cc508d849a08c2513c55d2119250e1c48037021e423c1d044698c4211a249dca27128624ec19989229e5f141c32f83c109653ca67228f2f08fa3ca2234c10108d1381e7038db108fa37fa513d0bb146a0cd4513432986e60ca2865c193033a0502864c19b218f06a40a043b1808a0ec2862d0bd037e06740c150c381ee11aa860c5050a0e119285fc5770ae61b3a13bc1cf04ed)) (q (ReplayFast.packedGroup 6 0x7aa48cc37306ea0ddc1188919045d47de38186f8a3eb47d42a18541180147d66548549182947ce3a6837506ee08148f8c5230a5a17328f7c2d722520b428f5c5f10b9547666238239191146fe291852f0c7d450e291852d0b9144a61b9837520db03d41474abf85f22afa62ec5b320d9315e2a9863e98a712447944c3d972a19cc5bc4b77806a08648d04293852244a414991d9187a32b2149c29122522ddc5fb829317f530f62a98c3c85270a441b9837105260d845ff4b778522314c5bb829b052a46fc6364c3d86ea0ddc8a1864696ef44a45e38c6918ba318c61e821d16ed30f661e803923d6401a61ec37306e2471461e823906c2315a8f5c72d0eaa17b48edc6670c85314e148912905460abc62951d998020a8c62c5141a282078a8e0c37306ea0ddc1018019051e450e2978204a2530dcc1ba837705120a1c2978019041532f61b98375195a470462c4c5d86e60dd462e91c1197942a603d8236987701c404b4c3780ce450c2c246ef80a21bba617c37306ee16fc04382369857148c10245218a42161a613d1270b092dce5b9874c984b003c1d64c218b5a0fca60fc00f206530762a191290eed1bbe377806897df1bbc803400d801a1cca5e3c37506ee2e7e2bc805f04152dce1ba837721512466296801704151d5e2d9906a8e9b476c5e3874d184e1d5c02190330e9a155461347578e9a309c48c8bef0eae00c48ec475788121d346138425083e2e7c6158b73173e307448c8bef0eae0a441bb837103ca150c61b860320e609b25b9cc1d00e630bc399870d012e03545b94c1d92322fbc8e2823b183929961bb837104c91d363a68417185d1d3648c8bef007215248ed8bc70eae0a44532848b18760b2c612874d23d5299648c8bef007215248ed8bc714ca1d5c14883a30f021df439a87bd03c607943a68c250596308461d8305183e18d28f6c549007247ae0f291e98e661dfc1cf51e780e64796399870d0131478e03a85ad07e947860398098a3bf19c42448634958f1cc43de863094cb308448c8bef238e30dc10d8a6506e225e2532d1c7186e1d5c1b986bd0d960ddc1b8874d238a309460e91db178e0b2c6108c3b0d1a19cc563822314c947762129032a3b704148db51d9884a2e7a619c6150c7d307e3068c33183d475e01a810ea3ab0f748e9c54f075147461b98375239f0404310828e98670dcc1ba86090c160a3c0808c32a38f0ddc1b8860304cd40f6021903c8e9b24645f78239238d1ace3a686b2923343a448c51cd8ab607aa8e5c37306ee46f28e4c231045e149400881ea92331d5c48c82c7236d24665cf875706e606640d08371184a47248e582cd178e05fc0b4891912360cdc49251cb973e30948e48c21033206841ba837123962f1c0bf8169122e246c17c88fca39730ec61087570d7a1b2c0209021186e1a34339837306e2047449d51c9847a471e60e91c586e60ddc88f51c38c1a039438f82fd21c7043c871863486bf05f41af51c18c2e0a22397c70b0e5d46fe1b9837106c146f603d822ea367158c02883b8a36300d438ec10f0e3a078a2f6c5630bd946b625090b894bb12841ed856d07a51d5e52e8c1f235a1d5a8d7c63514e71ef43984a5da3662fbc8d8875786ea0ddc8d78a5d06e629cc5048223223e307238fc2770e3e1d5a8ddc4b7028546e63068634a287033c8a151af984246cc5f791af04322dca8d7c1a7033246bc0a451b58c2a430a8d7d1af236a131c4cf51b3834e06648d99081028146ce8d791b3236f069c0cc8140a36b46bc1b887eb18420bec17e899ca36730ec02090170aa230dc8d987eb0ce630828d9c6bd0d961a328d7d1ad183e46bc5f791b1852a30828d7d1ad183e46bc61d8299184146be8d68c1f21022f1c14b8c20a35b0dcc1ba8289050e45cc293861700262f1c80b8c3b05722fba1b5c36b0d321c9a877c6e1160f06e487748d791ae115c22688d091af235c2278b06a357445c80351318c3e44c28d4ce651f3e0ae476a51a7806a07728d2c6ed0e36043a3cbc1bb016e1e5c28851a3814a07040c251a180d2467e37781e2a33b013c016806920f60e728cdc1610d4e13828ccc0bd017e008a8a2c1bb089e4512170c65102520b820a7c3550446053a8cbc4fd13e546562a483a084fb04cc011827d05d9414e03d81d520a52536226894ca327464c52c84ed1249464e27584fd12414646326867aa31f03fc07d81ae89f713e427d84e912d54636885812f057a05128c5c4f909f613cc4b4518982ae0d6c0bf518786e6055c0d751498196178c8a4515782ae0caa5a0cb3b089e23ba47bc2330bce455a472c8e511ee113c5a048e588ae113447251858bde033422250f582aa031c87a50e5858244aa3b3c29122e63d7234ec1bd02a3088c199869d02a2439418887670ed9460e03d9180a2c345841cf51818b6a08ca8bfc1bd21c9186e30d828c961323642278b08a2fb112422a88d0a273185c32251078f360584883832a8b431c9c89c459f8b3e148c2d0517b8dbe06ec89f5179825219440c8875d05bd45de02781faa2eb16f411a4797886a1e5c3da4f9384e63e4a8b9c0f5050d45c609884b2a2df0e5c1ca84dea2db185c848516b82ae060a3cdc3fd02be138a38cc7190f3545a60ae81aea2cf00ec05447e782621f9a290c7550a41459604b91638e1e1e028b0c58722bf1d543bd515da012) (ReplayFast.packedGroup 6 0x2f0c1b98375051e004c071801b006e24ec3ab84cb08c61e94390811102c602ba49dcc1108f6302449d877d20a2102c606493b806e1a0c08747a392764744608860b08f614cc5bc8bf30f462e02532c6ed0e351e8e2048423181201d42d684cd08c61e8c1fa493ba3a2304423d860b0522000c5fb8bc3057a2ffc49d877d0f7a1ab431b493b982211ec5c1471d86e60dd41b891730512185c1b08c19178606640d08bff056e060c356816d126111ce35e847321d22efa35ec37306ea185c161828888e714648748473174914661b98375058245ca239c37306e211cc15d836088e706640d08ba902fe18941b986bd0d960dc48e38bbb0d1a19cc49d4271844a09c429f85451952300482d8bac84e308948e8837306ea09c42a085190c2e0a3c14482c3058a038c60884731785146660c8bbf20b63392239c47d006e145c28c815103960dcc1ba861705120a441618b9b23962fcc087871b0f42118c2658757181201d4376804f16dd09c61388c01197a0b0c6564225a3a209c40a881d9044a14f48fa85490a8e2eb46508cbd195a0a4415f82c50c2e472c6388c8917aa311c1068035186e08e48d387332126043c2398c3d194908961128a6488e3004c00d80aa846f005c055422596ea089411b91d102a22e44106871d17ce2f7c60291d117be0544106861716d615342388c3d17c51c760a88b91041a033c5ba803923a20ab40f1873321261c0c5c38bcf0e3a11f45c5471d986e054401c820d055a1c7261bc0e319b92f3e8e8849124122e2a5c8cb75044a08dc5c88bcf007247441b9837518f611f461b8c850c2e0a241489140987b1a1c31f4c3785722e540f14c0597d611ec5b5c0cf02a22dac027920097230544107837706e2099c3018b9096eb08945ea8b7514c92e5623f80e721292dd6067827116ea00d40a88c71041a078c399870316fa2e1e027806296eb0a4415c8cbc844b08dc0a8837306ea44a48b9853305220af45ba8ca9175a31c46448b79041a311c11c81df0e661c0c5be802b044a0ddc1b8860304d508960a8804f019e018a0fbc1f7044a1c925c1c3a308122e0629385330b992de61b9837721512dd61ba837322e60a4480791d102a22e045ba804f00722de48d04b81807245045bcc151041a083c5bc4b75971611ec5ca4237a3a205441b98375042208dc01c91b7201e44a48b9860905221ddc39987310e061ef45ba804f00d12dd65c58b95187a11ec31a4b678ce618d211bc27106e60dd411b829122e632f415c8bd4846f4744650838f175a05442b2821104e2072c1b9837506ee2d9c1439173051232f4071801b17aa1824299803508fe08dc3bb8c470e561e8439284630b5a132c64c875788461d5a5b3cbad02a208445b3877703be00d45ea91cb057a47625b3cb7d0e5a1d54399870302a21594108837706e2013c0158c36923313341fa474d8ac601442c2806708a20eda0d5c051035505468f98151084a485a149c067215e16120a8cb81052605445b3874d1232301411d8b7482a330145c082930e9a246436681510a86318c90346cd975a08ec62342938d9a30140a885430e9a2f1c149821d200e1ccc381877f240e1be464a42938d9a0a4c3668c0502a2150c8f984090e661dfc1cf8b7c96e719e42c34293980a05442a181d916e61d3414981e497031b34626874d123230140a8854323e610245e3839f0ef240d46318b8116ea108c5c18b8700ea16b421583f298c71e0439a874d0d9a30140a8854303b22dcc10e82930eed31363a68919180a05442a181d916e647cc2048bc7192a311c5be84230526087464c8c9d0eee01d42d6842b24221caa366cc05007200c40158b6716fa10948f941ab88560eda0a8cb730e9a2f1c65c8c0503b247cc36283730d9a06ac0d0837706e22e440158c4d18c6109421182931952138c2238cc719a60f8c903842b14d22c1456e8acd0f0206f439a815103c9318e60281d916e647cc21291f4989b2dcc5c88bbb189a14549074c4d96e62eec90d8c05172200ac0ec91f30e9a318c90e8c4d0b5a331c20f82931952079488b9206a43b24643a6521b980a2dcc3a6823b12323132907cb730e9a2f1c65c8051180a07648f984090a2647d420f8cd3198e10ac039902b076d318e5b98bbb180a2e4401581d90e9a0dd41bb920f03ca0a441498205238215542978c630546191c672520f96e61d345e38cb923e610243958733206a1dfc9038ca9083e334c663842b00e60fca903cc05005647cc204839e980b481c602920f16de009c5cd5207a41e30148f99207084a30023e2c7910f89486681887c10b09485e8398a64a42b158c2c252138e0e484681a83f298571c3461d4c0598562dcc8f984090e9a2f1c1b9837506ee080c1028049002e14b411b920f182a30145f98c01084a2e6c038841f181a302421585ad0f0640ae81583f2a41b003c80f4c2b96e61d349068c2b18294836906920f98561d32906c3770e9a0dd410180490a8247cc204839f16de2fec3c08705043e01a2905c615216d4826073810ea3d347a40f15207807200b45b74cdd81ce0dcc1ba91d1051e185c66e4bf781ca039c5fb91d11821481683d83a0985f01c40398c47185e3262901c2af03c5480601683a120f6019a8ffc21f005a47f63c091fb8e0a01a2615c37506ee30aa80bc55b059a405a615cc2b06ea0ddc10191f9801e))) (q (q (ReplayFast.packedGroup 6 0x14142848b37092e133e22780e111d5125e2828507168e042c2848ccf092a32cc86f8c311712085c4f6442f998a142c660442d81161564021901f228206b4283819b0a120f5c070895b16c6330c6608b851962248406a84d1099e139c46f88e90a1a143c216842f092e12643fb495b811606b40cd80e10ab2010c80f83d72282142449084cd199a2e3465a80d50856139c46f49218116066c0d1850512b6339c67081851241339e28284f714a5256e04581ad03360384282895b011a13dc475495ba102022c0d6819b01c2042c282850912b62cdc475844f181e2e2410e89ec92b7420404581ad033603840d185050a123354670818512b6113c607823f191933862ac8043203e33761658cdb898e190a66ac505199313d447a488ba282022c0d6819b034614145ed818117c213346648b6d17ba038406a888a99932f6c8a08be1099a141465dc4f709fa2d3a655c54300620792632c4cd16f130f6186909897d3185c07a82c505192ef666e8066972701542b383b691c300fc2aa91dc8f5f1414284842b099a256a219c5070a0a1424470845d11c5042e0858bbd0a0e14142198cdb072e41f489c8467218245046328be90026038c2938ce7054a123c5c984250f5d2e4e24790330f5f32ac2a2894288672e4c67384331992133423b87ae987311345a54b9382162ef42198cc9099a1ebc23c847517d232ac4b1c42520391ebe0858bbd086633242828509166e3354206844f165230e4475410b88663324282808b021610543d78cab2282336c2668475084e2ca23d7c553011610cc66481ad033614142848cd52282336c266896317d2010c80f87af08de33841eb8b9301c232ec60bc0d50856238a4b1c08b0336068c282810502d60604266847912c5042e085802f00662fa460b8caa8217339c0858c17187a457a641c52f051530f62198cc919ce32ac245808b0d86109c6064c178866339c2aa80432272336c80f84770f5f332426685050a122cdc66a850b085633841eb8cba821710cc66485070a0a2fa40b5848f021632ac1c88a27182e151c15c8c3d0226336c341907d0e6231940f191c31905042e247816b0866332420a87af20a231943c0912f0e42336c073810a8867141c282843319b614248e384070036119a8e3c43319b614cc86044338a0a10cc3ab8bbc989f14144b484ed169d10ce2198c4f17d132462828509010e16fc2034c4f8a0a142420085b3083e102466a8407195601bc043803308ea313c1ce87810e1e324404b80d51725324611e823b1922339460b443381ce00bc200841f081232ac23e816b02161a0c3be839c8863126424b843308621fda8d3c0170151457e89c8cda83df156c0f7512f8a0e141487e512b883a0e8a87dc6170c8d2d6605d912e96932d645a44f298aaa43aa67bc0a501c12d66283850509d613d45a34b498a0e14145a484e716b130e606784090a0e142421290e9172632ac60b854900ca013c0288c3921be32ea66ec70b0e012eae5f7806c8f8f1ef43e345ed8be2171a166cbbd0a8233745d58cf7059a3ca45cc803722be0e843bd87550bda199c8af864317820adc4d24f29859a2ef4794855321f600e48958b9ca1f733dc85487050f96476c2f64f29a2722edc5de8cf70a822f04794847b21f60e8289cc5070a0a03da794c2cd007242545ce42cd859a00b45b442cd85222ef467b8541174e44e41d087810ef61cd43aa81e30bda2e743398bc1059a0b0c5cc8f29174544e65de854122be2e64283850522722e7416681171782119c23d8bb6a2bf124423e8bc1176e450630a90c0a2730a440f187330e0642a207bc0f708cd43f61cb907c99bb337467bcba7043e2da266eccdd19ee15041cf87810ef61cd43aa85ed21fa2e9a88bc2b903c543f633386731782190c14882c903c62e7287dc7810e0a42a6283850916d21be40348bb1009e437c5d050958aae44aa67bc039006e2e745cc8ce58aae0b1c8954cdd88123374200c5050a1216cc20045ed8a82141c28485ed1762437c80a8ba099bb104420e8bb299a7172c2e385b3084d331e4b48cb989d6258a652c6a702c20caa64ec05f21f93266866867a929b25344a44c958dca1a4a642d15f0b0931ee0c990fa98c714fc8ef4c4d80aa07e248cc073082a246261ec07301ce05ac20a84cd02221c6c81a87a107ea30de28f8462982316d460844618ada0f421dcc46100120ee2606c45b1819306615a823f03c930461898234981b13742668415165130262668b28980b16d42e64bf78c062fce2da85c897cf09348c044038b66100a5f1c5bf08092f7e0048068979f158c02883b68357158c0d54bc38aca45da5dfc5630b0d2eee1f383cc973700c40158cf697230b1489c4b8b82a208346384b8798b205445c1c2db18e12de6076860f08c52dd62a9842316df16cc2e64b6b8aa6191a501c33714191fa63ba87e88f4b1b741b447a3940607cc4bb471f8e9e09da38ec52508e714cc31f427181ca00dc38f422586e60dd48e8822504e211cc6008b9b18221c743d18c19058a185c15f8bc3051e2fec23e801300361e940548151019e2dbc027821324011e960cc81a103051e8e1128473180209c45cd871d0f4644a45e1803706e60dd414780e323a2304423d82910f4a1024828893b8f021c8408747a5844a47442398c110c1609c45cd871d0522300423d87a32252) (ReplayFast.packedGroup 6 0x18d21dcc0310216150c0268c910802102420f8439047631241cf87810e6a150c62183b90436078c157829518a202e461f4439809a100420f84090062042c2a184990f020e7c21c8c9e8933141402685090b66101c00d806f0022100420480310216150c38787350132401c655816304360a440918bd08873141402685090b66101c0378401083e00c4085854308721c343999007043631ca21ccce1081200c42a1809708ae31cc10d8c27200d10d62158b9288671594027821703f110b62a1906887db15041cf43b98522014c3bb43a38a86150429f8c03210232ba0c8c025006642d4601418b8b6a08d20b2c0412169034e30b82c516d502e630b8b6a80a7086c10e8b7a809b022c08585070336068c284842d009a2f6c0c08bed0a7e02e45eb8033091644ac3c0870501a6014c5ec90df17922db4027821700d1014e5f68bd7091614fc019912b0ef240d420a80730116066c0d18181096e014c1f8842b17b9014e0b3848b0a7e00cc895877d0f7a1de4818838d16c2141c28284cd09a62f841cb907d179a073c30681650cd219b439285a507da1ca43d4818b0936127402983b68317141c28484ed12b1059e28385090aca158c5e490df17b10596306863505322f42069cbed17ae122c08586bb0d9214145f2868b0ce2034c5a640b997da042c35d86c901722f9434586710906312c069c4ed12cd02e605c8be1099a022c0d6819b0a0a2f740698b6d01c20592074c5050a1210ac58240d397ba022c0d6819b0a0a14241eb8bd916da038460b40b9872201cc1c685070a0a41f45e690c108ce073c29780e3003242145b68bd917ba009c21580510de21e145e7404d885a022c0d6819b0a0a142402691390172034c074819107ae03840b38ccd196a2e3421580d511be139c4714167885a013405c80d301d206440b384770315064635d86c90d1a43520c5ccd7011606b40cd83d7197e03845cb842b01aa10ca0b3c42d017213340698c7e81d344e435d86c90a0a1a2c0748921099a11bc5a640e98a0a338c66c847712b5034e216804d017244e406980e882cb035446a40e98a0e14140748ce319be11bc60640e98116042c3388cd908ee125a069c6672272022c08581ad0a0e066c282850909920f5c07080d319be2e5c66b8cbf099a305a069c5050a1219cc63e8c7918ea11dc266842b166d02e60858ccb01a602e43398c7681a71aec364868c8173332c89c8cc308ee022c0d6819b0a1233040708b40809b10b40859139190e0e242a08033083a013405c8cc3199611d430583a30ef2034439281c9039e302c2868c5e81a3141c28485650ac630b486f8cb081731074019810b0a820e2489c85070a12034466f80b909161f343c0870501d21be465a90df233a30d2068c41d006611d448c878d074502e689c8b8c809b10b4643810b2272146c05c8cc319be01cc2d285a9171a44e402680d51999013620e848b01a200cc2a083a30f021c3c069877b0eaa2d9404a816f02ca323c6728c13043a44bc90086690cda01343fb40d18a82012c068920101d3087c63e40b98a3e146c216888b190e1074019810b0a82022c283850908ea0e8c3bc87810f421c3c60d8b6319962e1405c8b7908be118c005800901d203ac0c585db032230b486f83b901a6059c0689201043e31da0b3c7190869034e20e803302ce034c04a43b9811606b40cd80d5084e03841f188ce83231de43a9841d0066085c5e181f919aa47fc05d9178831714142848b2481731074019854108ea0e8c3bc90310a0e142405c8bcf1962437c6168217233902e65b184b70bb6134434d841d0066150423a83a30efa1ef43c0870f0ef21e84818851f09d618bc334866d0e4e1ca43d88769017210e40c88499077102e60c580b918aa14420c8c7690322143c21a43b98a3e146c1dc4c55883a00cc2768c54964b109c5924c55889e025260dc42d190e1074019810b0a8211d41d187790f42147c2668c6508c6002462a8c6b0a1a306c5cb87810e0a00cc6734c558a3e10b46438475083a00cc085854107461de43d084cd08c6002462a911518fd44be2a0821d0b0d44562a083a30f021c143398b7b19cf087403440db889e02dc0dd911501b531562168c8708ea13342828b0f085a222c6438475083a00cc085854107461de43d084cd0a0a31542638b4c98ab3194085867317fa143462a4c878216326c6578c870ce631ca670c5070a1215942b18c2921be325a66ac16701a62ef404a4c87995e44e46518477099a31fe35d86c90d1a312a445c42d02161aec364868b1116326c6578ca70ce2120c62584cd2272328a625c5051699222e364842d0d761a2c0858c4b111619cc3388c7e9897042c67186c90d761a2c4458679190d303626684bd168d222e4458ccb19c6120489c850519be256e2668b4c911714142458b4d09d62d52361c0f5051914362ab90e4885b042c445842d12b601cc8a086c3082a3354670854100663034286839f0f021c3c2a984f701324204609823b180a312a286c4150a19303623a8c0c99c310548a086c30a0a328c2668c0d09ea2cca66ac08b084d33162da85c692b745040458cc31936107423a84270a1b1414217cb2909d62cba216c42d085e45042868cd91243142c666450d8116133424b846f199e143406a8b8e91d313d459f450d811606b40cd80e119a9125e26681ad0336)) (q (ReplayFast.packedGroup 6 0x2a25c9c02d00ce41ec3dc4a29a19a144250fc62906023e0a198ca1f068e0cc45144a1f943e0cec51b4b9180f602aa516ca4d14460cdc5164a6594ca04423e4c1c102fd00162b285850f821f243a9877f000a0e7a5c7c75308652e36642839e971327241aa8906970b0444005809896ff262c47e834d12f12dee00b823296f315048b04b778562470a5b3c53f16cd134603884d08f2f113c3cb4b71855a2dda5b6c45122f52da6353910696cb06e48844487890e2a62085c54302151bc601a86f096c7154c2e34b578a922d5a216c02b08591f3610b8bc28f3300e45cd438987121f320e6c1cd0f312d86371837c8feb030c3fa4b5780720e7a592c1d703aa2c6e1b08b1786ce055c1964abb8a821ee24ebc44f13ad2a662a283a094e703c409149eb8382457216fc64f05bd256e15682b11a71256602e83ce924306740ca818091e701640d748e9838202fc0d748e381ca1c9a46ac15104220834640488ba17e3ffc104487fa2620a323fbc509018606ba3a8c4bd0ea1179e2f3853a886f02dc22885d7086d1eee30b863e8f5f01ec11a47858a0a45a23c1c1c3070d1da680881408ea31b6c8c8474d8f761dd482a43b18aba0ec239cc44d14751ca625e89ea8e4f00d482681e28e33278c22689ee8ab7035445041e98ab60b240f446f58aa63312378c2ad03c51906263864081a7154c84885330b8d014e06980528d372ce422788ec8d17133461b89188cd300a437c46498a5e148c32345db8a46125e29685c6892b1ccc8498108877311fc31a410b843a078a079ca7303c5034e08290c880df1d4c37e405380de0ee4026810b0a0a44e40298c13173a1d5c4b18c0b18061504208847507361de43d08c6501a62fe2074c07b0465034e069806e81a316d4079405380a6042c2a1806f009a141424b83ed0eae12540748c9b007211d41d0877b0eaa31dc06882910a86086c14a858718be199c8b64495852244e463e8295054e31843248c8e81d3133424b80530216150c28385050a12176c334868b162e2c1407490df079e012424a8ca7199e2e3c227821d240112562858c9f18622e242088211233903a626680e9092a142c65940e9999e03a465b468b8522141c28483df177614bc35d86c90d264242334c4750cd1176e02985050bb62c3c27a8b1a8bb7131c1488642892f01bc89c8553009a042c021901d083e258c5da901f17662edc24b83d716d22ec40158051085608743c190a902cf1c143c5405380de44e42a9804d0216014c0b3869b175e2edc021901d083e2ed480f8bb3099a176c215868b17611a6e33391390a0a1d5c4b18c9b194613342ed85050eae326c67085430a0e142464f842b192e437c61482110b0e1f2c39a81e300562dfa334c46f194d176e2828509059b23a459b416780a6199c0379139009a042c28385050a120b343ab81670436084461190df18ea31f463b8c79085611d42668b368b4b11d42088c0882cf00e42a181e30e661cb43bf8755073e161c20880d080a7042c2a1806f2272013428280530b4a059c029806f2272154c026810b0bb619a4021901d083e258c80f8bb3176e1a2e1eb8497977211bc24b46698a8644e40d486c919c2328c61482ef18e6403c62d860f01da0b6c13b87510dea1ce439881fb0002078a317c04f2341176e0b3806f227201342ed83ed0c5e328a2edc06f2272154c02681a90d921414284901d083e258c5da8b9117662e845d88bb708562e8c17884cd174e0b6c55d416780de44e402685db02ce2edc4b18ca282cf142428390df0bb601bc026819b034614143178bb1175e407420f8167176a2ecc165842b099a061459b84f70f5d18be4b18c7312c6325c28287571936042c28384cd0c5e329c1f184c88c5f141c2828679092a2d5a2edc0530216150c0379139009a14142d2c039059a078c3ab87330efe0e7c1d084750822330a1f6c2cd175d059e037804d0a0a142489c901d083e258c5db8bb517662ec4266842b1531014e029810a80df0ee4026810b17322f142a183ed11c22f5c01c85a50f021cd40b3806f0bb6078a0b3c10b02ce0ee45e2804d1732150c4708bd7007216943bd87550cce161c2edc21b17a101be282875717b623845eb8543007216943bc87a10bb6185430b8be100de2f322edc29121211696282875717b610441cf449b8aaa14321f6cbed009a2e6408583b9178a2f741f688e117ad0fb61f685050eae2f6c1c685430392059c01c840b073e1de43c087250e6a168c2d68bcb00f608d42d281e305460ad424d8bcc8b4b08440798bc88a1b00fc80f449b86262f4a1f6c5070a0a182c3068be121fa2f321dcc04d02ca43a45cc4191808207aa037c4cd08ea2de2026c5050a12013464883b9080216cc20f84070022126c0c8806f216a2fd2037c06f0a0a14242d98407002242d45b843a3889e2942037c401083e1024045810b035a066c0d180e100de1c3c3c083ed1806327c67280d51916061411e816f10fd01be28285090b66101c037840108120e8c06a8c0f19ca3234268c23d02de02621d1c08b080206b40cd80e10a0a14242d9840700de004420f84090216141c61d8095047a058c1d184d1181e300c1cf87790f021dec5fe90310e0a1d5410f874d00ce301c02790df17e1134608586bb0d921414672901719261a34637867311e5126e85a8bc48933009c85944398c16) (ReplayFast.packedGroup 6 0xf4a036c657096501ae036800100d5471e16481eea38700fc8d5c54f203d469e2d98406a3430f3463c919f8aea1b3a8b0cc2d22c1427684e8180a33b109c8c8c555203d15762ae901e9fef11d42458ff6a2f7046c08a83771e4e06bc0aa9104a2c31fac4f8862d13f944be0e9825aa1df01641e746b3837226d21b7c36f0bba1acc1254495806a12540f144738aa611cc2e34a0b941610fa66ad12f1fad2a3e66a8a7d06962a3a66ac34306a22b9263bc45121dd282e1e980590e79280e5058a03142d0eae02183aa822716c42e3410d86ba1e0a001c1130006043224bc54b0c06125c2cd400d801a0772487c4f7121d17ee2fd8c7685071a9c1414487805a121a085c02b021530de32e8c368277198c09d4bc98af22f2258cc02719a92c36586916109722c62883c5ef0bc6099a55ad10715572ad417e830515552ad655a82f915c545e67ce8f1904223b528b6cdf71e7e08ec76a4f2d9e5a08347805169883a105c6fb5161897e2c3658984bd1619457e50d81f3140d45767728e0b04763d3a8a8c48309023f328a0d0a5084d44f62088e1ca19b08ec7a54e9f8a9200e48f44987a19a261a6e2cdc7081637126dccdb9047a3a7a897cff708fa3a72895c16b0222002c04a5115806e00e471b510980fa108c05745738ae60812883c9bf13a60bec4d84bab8a862eaa39cc7391485355e2a1805117d934ee6ab82151a7533b6681821519d943566d38d45042234d2866c44d12fd43266b38f15042e3e02861c9bf12f60d244844c2180ea3082512ca2f123e0cd45124f4d847e08e46e74e099c123b8c11d8f4ca183122c23a8da4a09b372c1078dd8921f139c4874d23a09a33ac11e8d22a09b430411d904ca18333b41088d02a15f372c10b8db8a15301c40b58094a11b404486b50698a8a3c3278ece5f1cda11ec7334ea9860a0bf450c494381ce11f44a14d479d52351c69b8d21042a349a6a3cf1d043608346a34f1da0d235d2754cf1d043e084c10c8ea89e3b3c7475082171db13c7610e820f1e3942162b9906ea0fb15cc12a906ea0d3084469e4fa18aca084460e4f879f0e124423e8fa09f0f3e3423f8f869a2741a46898d1b08f6347a834d069092211f46d250699b1611fc6c44cd9841e3362826cd57042234ea823c60b0c6d405e80b8d851a52084469f5017a02e3b9410b8ea2a02f083c10e8f228f1b1e341f94ff1962211345814fef889227327f4c54b0b353ea689e84c89e573cac7d44fe19fc2087c1098f2c9fc33e7410b8f189e573f847958d309fc3084c10c8ea49f533c6476a820f1add3e6e7ce8f19042e35ba795c20d1a81339e78d8fa3042e35ca671c9cf09ee2422670c9d3097e273a66fccdf042e087474f4cdf9d6a083c7884cd9809e2fb60158bec99af40440a44bc58f7200b45e24c978c42325a667c051009e3caa665cccb127e28ac19e8ac2999b130c81b4b2989da2ca2665cccb06920cd45104ccb923a0ccc49b4cc38282051c09884c895c3463c2334add95ba2b8265fc5430e5d2f662a48bd885bb193c16e47d78fae17d256ec44d15b932de36f908c996b06f4371851120be45fa659c09d014604ca397c23b0e5d308e0ca81a501c12ee620b840d1f5128a636d8bb88ea30534611430f8db612f4514875085bf06740d280892021063616f818d061d32c62278adc995f01540fd47e98fd24642655c2b31d29329e7ce86711f3d328e7cd8ff10ce63fba64cc1bd0a211f9e26187e6992f040423548cfa2fa233a649c11d2179324608e82d698cb09ec6328328991f0f240304bef97de01a2645d12703bd321e2b883d498ff185c1454c7d817e018263cc571079916967f08fc90b4a3fa263bc54b1885287e1a38a1e93af01e403b81ae913f275c44f8449113931d62dc823298e70f8c1f384c307a931be04181ae98a34044628802298d705cc0574c65833a0bb2630c00f002e02ba62fc5b90461316e01e904687bf2eec1ef42e183e60b8262ac3d507c1314608b8140989b06ec227851085070a0c8a84c4b8b5e171a624c1d303ae0baa2b4c5690b31310e2b4859697a316bc2e446f380561bcc21645e78bd6179a3f1cbd10fc50e5e0eb83970c4214ea61fc12f215930de13f910a986b05642354c3182b20602616c62b0c5227ca614c4f309ea2932611c45b09c9306e03f8232966b42dc2724b2196422c543158a8e952b2cd43158a94982f18b43f54c138c52189c4d24c0f9476112451c4c0d862608c2605c6db0a213026047891c980f09ec82c49d788aa275a24ec1290939059e0b38066980738943398e2697fb138c26e815d216d2fe6326849e8963430c2584bf58dbe14425f8c13904152fb68cf806297cb158c60e4b9980a22e6490a4be194ae13e45244bab80562eaa3b4c52b0a521da25eec02b085a0144379413b82760bba5ecc03917b12f6e2b38c4c97b346ac5ab472f806230ec397900697af2ec42714a9b86260b5245eca9b089e22f25e9c31306c52f463ac82e084e3124416d860d04e1228e451844d113d2f3602d8208979705841964bc980be41ba5e2d07b00d92f0e0278b928f13159421987890b092ee63148c990a212ec60b0815906c92ebe02e84a907a52e9e37e80669747003c8d34ba19e060a6476147b7837a1eda5cec07902ee02ba5cdc31704692d8607a828a8f6f1b8c3db8b60973342bc0334b978036)))) (q (q (q (ReplayFast.packedGroup 6 0x21e48b784eb10e541f673984cd1ced04de32c837505da0bac0d4813720fa1b3a30ec61d08c9446688c83ab0301458e0e1835d03052a6e54d82d6943f25e44c58989143e25ca8b0c1bf230d30c60df8c30853f3e7c78182a71f75051609884c502890a7614e82b505350a7614e8e39053e38ba14ec29d056e3b2a89ac6cf09ae31ba897c63d0d2144a622689cc97f304945fc50e793b22784280890a89e713e427989f2a1c716bc2d886cea11f13d44f04891869222424f3c44f13cd41a636386b90d253c2e78486731e1503161bb80c5010a06ba4fac4bf097227d2830c5750cae0f5281fc41900660e7a7c3d0810d2131762118c5c812f01cc04b47bb8f760b3a7bac5450a823e9a002c54100093c760198ef78a8215945c64ee98bc6321a65ec0c3248d29d617e8a74981706ec6054cad825e2f32654c60d05323dd2650d08f000532260e3903898ef1a941964c71809e084c0344c09981222aa2dfc0870b7e08ca637c61908d531668188bce988f0a8c15a82b91ca90a6e14d82a105663da214dce7b0536396a617c29122c1306632c87d29803178c1e4844497bb1b9c4da4bd58a4a14cc3234bad843a2f7253dca7b15020ccc50b409980e605bc20a80989717107c5b7493b806e24ea5c3c50722692e0e898828e96fb182c07390e296f7094c8374ad1895e0f5254ac0f1024604f48734a618a8e3062526c19d0651288e05b8c769403176c3fc433b840a080c2968b7a831b0cec0c649ff884648d24c6c22f00fe31ba4b8cf871e39249e60989aa922f484460b8a94906f03b491141df8a86077a3d1c7a3207e3bda3d1c40f08323ba2366c6731c351af629b92548a331064019839f22c602521c7d1a7084d0d7e1af8a4d066e288a1afc34b06662b4219ac5490a863e2a13ac54120d1089629685250b3107de298852b0b3107d60ea912e801b146460083750f460cd40fb8225185e00c40fa8bd5001a316465e82b912e22822006c15106ea0a841af800d141107d628c8c01044a00c4617833503ee1e8c0a8837306ea45cc62c835f001a2634504400d839609d413981f303ea20dc006435f86ea0ddc4ff82731401089619a81f70f460dcc1b88bad044a46dc8e58c59188e0c341af8c88866b1e8c36281a106ea0ddc35e86cd19122eb48db817d23962e0c6238223124e418427184ed14c107de1ba8b7d170e0a443d18519180205440e5837306ea0ddc1b891cf044a3284018838f17162f5415e9129058a31c464486090a6632b410682310a8e0774623872b0e621ef419a891703ee281248bc33705f618c219ac37506e2286419a811d122d2e2e1ba829112e22df64ba8519171630024b8c519180205441bb837112e208441338603195125c61ba8373239e32841c78519180205441128031185e039c0e5837703ba1cac37681f512e11e8e5be815106e60ddc3d18b8382a21b341128b8318b11b3628c8c01011647143664b7d86ea0dcc28c8c0102a231c410689ac931b0a5463846bd8a32300411c8b7c8a33146462c815118e20b6c4c6837306ea1af44d6897504462df68e28c468a331464638498d82a20dd41bb8c710a32316416d898d0d7b05441098b7c8a3305441b98375239e089435e8519194230bc6568bd5071e039c23f802f05622df40e5804f234945960178169013141865d69229236d411e4a884fd165d3dd62b282db042a161c3e087530e9e07ec004827680830104810455d808a157272cd1650f711fbe2da86d08f1b102c3c68b568eb30f7486940f38a8e03cc82346d18a96180c2e3446381ce11fc305846288fb11f472d847b1cb111f6248847d1ee91abe2aa9060831b0bdc13986990da218a40c687ef0d5d06363ac8765031949665e480cd0b2105760af815ca0cf04c483352578aa6418292ac52b0b99494e2a985c4a4a305843538328936b071c1c347f38d5e1fcc3ba89b4a49f154c625524d8aa617321d4c5590751492e2f583c7088948fe1ca8553247d492635c86c70d1d1f9e1dd87e70d8e10fa0aec15d0045443e2d984048d470584887469f8d3e1a8c29d52478bc61cf2922c54708ee1ab415a9046a03f030c2224c438086407a32dcc430b2e15b4222456b8ad6196c29d5243849a2f22920c03d015148fe2d9853aa47b17f4367478f8f3a1e3a91dc7330e0601aa91cc0d500d5480e10d9202a46f058c06780aca35f19cc1578c1d0eee14748d75229807648a291ac07d007602aa919c42300fa02aa918c24504d148be00c90b680ef01dc03e873ca45b086c378522b8086155420f9032a45305f488452278a92489601691fda3fa0e7a911c60f04ed488633c858aa3ff009c0335063883e418a8bec04f23fd2bee33386270c863fe23fdc5e30ff64602467c8cf22fa113c57d521d86ea19643674be3810e2f8a2c8c05f243916362c8858d0a75487e32b868c9fff3ffc1054c098122302290ec57907a112ce32f84b2a2eb0c648ba4b219642305c54386291625305e3138c168c33187430c86cea437196c367861d09693bb623b8eeca42f0ae43935211965e2a4c3148b2ca41f15bc10452098c26184436747e983721b743f48368a40f06e41a589b4a40304640908f26a0f302ec83c51f58caa194c29d51f38b6a1eba8f4c6e70219477e2eb84510bed47762ca8c94a3b31b7c8ec51db877646128ecc1bb08ae14428e8c4ad00ba) (ReplayFast.packedGroup 6 0x5fc300c09b0142212a2b5cbc908861642210c41f0b6615542b683d9075a003c00883d3080a15ac1c886010d5d043e210855516dd00060008009021d3146298856f0ada0184011407980f231aa60ac6c70d721a32600c11523ed2c9625c8cb48b1702740704589a36601448fd878a8a27162c28985888d3f00a403445718ae2467a1c8c3910d3d15ae1c8856a82bb0e440ae41538722054a568c39123e929861c89200936b0e448bd458d87221632438c39119ad21ae1c8908c90cf0e4465942df87220b7a432c39118a1179e1c885e690c30e448cc427d872209f242ec3912209216e1c890528bd30e442f4485187224342099c3910265212e1c89010826b0e4409a40238722008a29dc3910a75051632b8145098a0b2c347439d80660e72423c151182a08545fd48458b2a195c2608c94908317f4302883d8342219a29bc1d103a614dc6a3429d865e0a7209bc6e7026d20ee2a1920290732c940a748258aea2b4240bc0cb180120560188a6084eb152413a480f8a8648b2406c12d21591abe20f86ae90170e4412281931e4d201e017912a8de708743794647843a355a29bc5370da118b6061873c86231b7c817424ba2fe41d41254247a462064a0a7c193048a18b413283111072205c123862d0326191c4038223029e2042403c4fd1015191e27e880c829f205c18888150d7a20e43238247032645fc3b5874b0eca2d64851885b029e203a188c647102e091c316819303a214dc0ea883b04461a6475786bd100e468c052814d1bc20c44368884b0eca20943b5837e907720e440b84f510b920e640b81d703aa0c940ab9123102b13f427588148c8f205c123862d03ae07541a583550c8e217c4064817848e18b40eb81d510ca20e4199834910c2217c40b48399066074429b81d30da2405a3c8c7911841201e316864b83260914132424790d621143168193048a20f4423881b100e20ec36b833722fe1dac3a58265048e41e442090f70d79091e0ea824710a2353a123c1d703a6064c0f98839048e0dac32582ea90d713f44234845908e075c0ea832502ae448c42284f1100d18b629585370c5a21aa437c195070d21ae0c9824510b309a442bc6e913692156111882290a307440e981d51e1e083c757484fa19e2082424c1d703a6433a0c9c193100720cc27a882a8fff448c41684eb106507d61978b06832720440c986031091064e0c9881104c207d440184f50ffd07d60c981f5089e21ac27a886e909321240e881d322f207440e98f2c909307440e9857d22f2085410d8ea4903b3b0c76a82971c6d204629585370b8d2026404881509ce2042404c4ed09ee21c2323c83d10ca0cfc42c41f5819a17bc0fa41938d7a202440e86470326212442a912306c20474618484990ae13bc428481d8c8e064c424881d22460d8a424c0a51091207642b84eb10a9191e0e985370da2074432390171039212e0e981d504763c3c1088f4e9093064c1324835a19a3812323c8350326213c1a588568c8314e429586408327075c0e98193219e212a0c9c1931092191c404c85709fa2022426c52b0a6e18b613185c68327064c316884c8c8f075c0e8811d06ba0b3a316c273106a20740eb81d105ea076c75c419383ae07543168357032518b642b884903ae075482f88090a720084295801510a2191c09181070c5a075c72d81d31c8a433c42582db1cd9448e0b09122a3ef0e440e2811b220a466404d80e089d31afc35b835709d20ca239dc02d05b6159c8fb873aa447128464e40e986520c942de80e89d4f085c10e8ea6a40f19fc34286ce8e5312fc39451a58aca150c1088586a32f115c45d51738caa15ea8b7c2171c7d45ae1c886a10d4a1632237c483090211bc7e951259c0a05ac73a512383ae0754353832ca15f465c486509b8a96171284cced11da610ac76a502f8376115c892474d8dc61d3222ec65108b93d362158efa8ec31d84396487b8dce1b9413548798cb20bba40cc3590f051fa631583010fd111f613d910a872b193c17d867a872711f47b64391872a0e4427a88790726139c43d4393872a0e4c40c4395872a13dc43c439582c60e526dccf4d1b71302e22a81bb18160244891445d88ba127264cd02f177d17de22b85f68e9b1d3464c4447889a111a82fc35910bd413611d8df8989b1b54903905f189932be374810c988f0d6c8b54193864a0c9c0c986b5070d0b8617a82e0949b11bc73f47418c1e1d0243bc1bf213605fa439c11d028d21b676d8f45047637f2433c1a30d9d218e16583668e8303b418682790e82426242fc1570649214e0738494908709ec17582e90d7e2932409c4cd23c5159e2b38cae90030de413745358376036214dcc47053514a6857821d209913a60c98386888f175c65b439589fa13d4409439382b245ba1c8c813072645cc0ac887307220e542138446872745cc0ac887302ae217c0cf852910c60e4c40080a5088f13a443343938dc6022c8d2839310da113c4218333160d0e4e1c98395088e17bc429869d108514a6045917302ae217c1c983950a52200429a825f1086214c111887710da444e2f1843e90ef45148898b588a6b45cc0cf8529100246940dd808b07260e5443b86df08ae110443685d70e2d14a6294853504c602942e451a587260e5405a80b7234940ee066903aa42306fc08e8182a34b21b481d8852a2e7)) (q (ReplayFast.packedGroup 6 0xab41588f0283bb47940ee4a3b889e28ea79fc6c509c53cde2a38035222d3cd62da8c0c812f00c404b493b92761faa658c2b91ce92b3626c883c918b23142278acc9563226c22789cc918323042278ab0919332c44644b0b91b6113c5854f278722138a38dc37322d61b3a088c0e702d600bc2f9871b02213c3e301859e9d771f84751c5f921f939fe50b84fd1229395e73f82ad052a395a73fce6505423d7a1fec3fd09bd3966546844d150937f652284bd147d377e3aa8512895f12bc8aa4db9810a101266bc8e918c1332627a89a4998321840704cb9832e444258bc375025e06ba193cb17064d32de08b811f101532860e280c1035d0a6e14d8cd71c65327e4e8889b203e44a2274c27b06ae13a264dc80b04b5326612685be991b016c02b81ae835b039415281ac880300b420c840098df014410f869e98cb14fc80a4c53827611a2627ca7302e705cc0d748138822204a61ccc391d36122c73f4c3988ea11dc7414bc18bc61cf42218c1a976f020c0d74b778cb21a320bfc1c302ae0d640bf47df8a8e0a8401a91b916ee1f7c39a86f0976b152c08949e58aa62dac5ea86110c2620842e3467d8aa6180c3688113189619f4112499993ca13ac4f448f3935e26643f582fb1339013602688f28ae301342b84421809a1082410c04d10412ece0269206818b01340624b83809a438a5bec04d22692d6e0268c6e969f01348b04a95809a2a525a4c04d20892636026898c968f01345c14ae1809a2b8259fc04d243521fe026887e936b01344da49d7809a275a30cc04d0c312cde0269208966701348d04b29809a3ffa57cc04d243929ce0268a729117013444548e9809a23a2578c04d22612b06026918690b7013442d4abf809a463a55ec04d22651f5602687d494b3013485f467d809a19f2529c04d1f1103c602680f08d9f013436741af809a06ba4fac9f513e1284e0df909c91ef110c47b486f809a23cc1e847c78a7e18d43e3858689f713ec43749c38052106c06a90a892d7146c1f949538a3e0fca49dc4bd1511019606a841900c923d62b7850491ab1cb43aa9214913300ac60e462f8056083c31745f78a8a17da3ecc899089e270a3bac56d07c11d9601591950d9341ec034c02b009e083c03446bb803608d2345d17d071117de1528c528be740d43d0868a8bbb180c50045098ada0f52283c56f0b35141630187f8899f00dc650440181aa39621f6ca1309d6285a1b5c3cf22e506b649d905083530c1455f419ba2fa2aea026c04d0336139c28281a389ee13d44b5419b989e013428284fd1971014e2eb844d0dbe42ac05885f6809b066c863811d034644e40be81050352013402983ed0a0a142459b81ad0336133c5da4053a27204140268bb708ee014c5e041a9834605f40d484f509ce2d2425c85090a0a2cfc0d6860316522d6c2eb8cb703761bfc47a41a983460cbc1b584eb08021f3c3ec87650eea45fc19781a90d922a943688af70a660d643618ad905da3e4c560440186d6180c275857d0a122cf45a986df089a41921b5c5050a122cdc2838b470afa068c2ee81a90d922d3c36a86d10c0614cc4a98b4b0bae17cc3e787d90eea0dfc578835915aa1b0c1b582ed0ca22af21f6c04d11aa100402683ed083e2eca2eec5dd09ce13d42828a588bbb141435d424b8176177412541a38a0a068c475c2cd0d77295c2758a52859b13d42738a588347068c0cd818508020b345a48c8d0116468c2828509166613d427384b9167e23ac0dd80b70d762be45be851095f31b6c3718b5d23d22be235dc6bb033614145538343070e2be2599c19b059a323435d8b3309d630e45528343070e2bda61cc1a324212df63da85cf0a692cce35d8505169e0d441a58a9f021a2bc2166c1a30802468c28482cd09ce13ac59e844f11e10b36282850911d6113c16648eb999223aa594c5050a12254c27a8b5b089a2cfa4a9c5050a1230e459b48d5899a2eda1f6c19b034606041f68105009910062008505085f10bc27a84e7166521be43784f7165121be4a984e712a1215629985270b9110062008855081a104464f840110aa105420688e11769215642a8c9b082e330242accc1083623845d94237801e08da423c65918321a4c2b7906f028e40343ed482d91aa211a411cdb91e1e374c11d8ea2893b194424e44e989d2319417686b510dd2086302923c903717042e1853a8ffb18f431d853a8d4746cc10f8c988c970ac45be424782c21a9c65283290b7e0624351401d8a6e091c40f8193048a053c4168247103e2124410883310361ff40a7819303ae00740e981d5002a058c04680a90c960d5c41182231bba373c16d8dde905b20141ae82648c97058c0a7836309e2448c4164247848e192c29b8ebb109e0bdc41886030d22131c413464b9bfa14dc1238ebb0522064c32586e91e69192e3258819103621547934f358d6a20e26fec01d002a02a429b8ebb03ae07443fe881b100a02346f5cdbd1bfa0a8c6f54f2d8572394a427c1d703a6213a793c1d703a2075479a8ead05463d1275dc2910a722daa415c5371055378629b881a955305645544d578a96171a479c05d11e51e560b086a7233611a41944711898e4772358cf371d620a5479f43eb82a6060206cc0b70372024488d83eb01b21ac43ca8710955307045544cd79dce0a9475d4cb38196008a635c1bf033a) (ReplayFast.packedGroup 6 0x29404e80a3197a0d8c1b985f90d7a497c0cf831b1082056c13085fd0c0a20248888023166601842bb8204a4bf02943fbc36306e6404235ec8091095050e49a81c501c202fc05e8c7b184649c4061cc0122f101e613180790d7a0714061926f0d7a01e4061812f06ea4042061c12f038a038405e80bf24ea49c203cd1f10d7a071430180790186050c3628acb0aaa0f8c9358c73197a1d5c26d86a70fee18041b141438c0647c45c080790186071492f927702861fdc3fa83bb0cca210292fc1a124f9050e470860524cd030e0e28c2301c2052c05f926d18e501e65c091f1038a49cc03c80c3197a1fd42f192290eae18148db814309b640a44fa4143838a1b3c93b8665094e050a03cd27323e201e43628261040a49a40bb925ea4d347c40e2886f0c060cbc6a3926880f349cc93c8079219549e6939927924fb471493dcb59236d49e69398b8123e2404493bc1310cca2082939c6bd038a308c07080bd017e49cc0e280e1017e308c93acc01217949ce35e9271927a0d9a937c079207149b679490d6a4cf0f8c0e2926724d7003c5ce804ca4d333847f7c7f513963fbc7ac526787c615c4639486790ce308a932d06f001e2e7464647fb8ff6460400b83d4a4c747c41ba8d4720de003c00b805b173a4604474922d86ce0d8c89c922ca4c32cdc31f525f86360d8a5cecb9d18f5497603c8c7a89672cfc259853aa09b3d0c6fd823b1db13d067a0904d1dad496e32f857aa20b14ec32f91049b8b1e8c6e24f3d9e7a37cc11d8ecea4ab389c11d8f5694eb0dcc0d749af935e29d20e8c03d03a20b1c0a0886b24aa01f465e49b7807629ca481c9b709fa240a483c0df01ba404481489589207244448182fb120d2d660be8b5906cd495602e813107a948f62a18292a41b3c549068f7aa46b074486b893d212948c660d86fea45b09ec19652178072485a90ec1c51919486e01c8565242f08445c6437f86fe27344c789bf0472092a876c34b21d92f0e2a18bc2a41b00b4149518f8576463a8fdc4ab02ae2b0a5e1c02b17850dfe4e6898f137e0dfc4ea4293842e0a4a83ac40f0f1d2d6615e918e86ff2d6483a837e978708745cc4ae5a3f621c2325c0290c9525162a4820f17851e3e21584590f1e3082230d20d08c124d629b882686672b941998935067e25128fcc5bd0d9d3d6665a89be9e0b38a4782823b1eb112a602684a9035d34d61e683cf184b148c8fc4aff956a078226ccf09043e34d225ac2050406148c612446b833a12d426c846a94eb23cc3f5830514e926de4db89c905f627f2575cd47105a296410240af992602ba562c00f220524f60e2886521ad0cce199834b12790d7e1af8ac5067e2baa572c34906aa0cf45644ac395fe2b9419f8ac295ff0d2c1998ace95b70d0c1a7835112892b2e2d885cc94cf2bfc5338adb0d3a2b2a851c3dd084d3d168518f45055e3a52908c5b30e79482632e82eca2171974885520780864642901c5b10d512e6e0418b9aa22f432c81c9116a403020c11a51fb8076051a8fbc0a3013a21aa8fad11b0659445e2b78b2890cb047c4324079807601e27e0c27b06c5294e1b986cf14a6445a4c6cfc1131947967c286731f9946ce2a991a19706171a8ccc5bd23312f2e3538bca9d6f19cc75b40af93ae02ba848cb372121467e02683d4a3330c6411851978c3242da8c7c32d06c5461e1fd873c96ef1b9c5bb49f5809a0f4a394c72913e945ee6468202a2f307040c0516b8d7e0c54178516197fa11928aac65d0d9d44e635f831505d90a9676d8eb9054a38c2833c4c320cd44d629790b6a26709140c9817701423efa898c6291db544ae2f2824503260ddc3728ad10d9d44a652c8208866b0cd474f8d691f161e2478b5123891a30e288dc5b1222f1a8429d5111970e197c29d5105878215ea352c03d17210a16142832d0d4a14ea87bc1c714e5438e22688de96ab186455fcabf216d25be246848f1f19259e5aa84fd12cd198627a896e8cbb198432e853a89c70e440ae84e2a1a308d4299828e8b7716ec36750cd8b6a14ea863cecf091a38c285fc6cf065a2bc433250ab862e020c0c54fc1862e06ba7dfc3771096328265bc197034a32dc0a044af80ba12ba706ce0d1f7e3f0433a8fbc9f7f19cc33c8fbea0bf1b943fe8f8395a21a327a5c093012222127a4c13d027e06ba601cc031bed046608c88609c1b3e0c7c086711efd32a6339853f19512ee62ab8cc491233d2c2078f48910722444414af79c1a382a4a0c1f102a22bc41728b830a7510465dc84111f55054e1048153026606ba49fc6bf0d6a1a32255c4ab20be24fa255c34b0692253a173c4ab0aee0b9c2638664919b23341a5834912d122461a58890919b2bdc1aa89409107220c1aa88cca153465c55050a39e8a38da5c4cb8906920d2c489509d8be24852846c2ad236142260739216a0f706fc8144fb59f060ae472e4411977210426efc4870ce2377c3bd4cb199623eea208c4111f69419601f84250155417e1aa8ae4895312a41e74b8d8a822e32642c541190a40fa149c04f0aca0a4a829ce031c0210ac702505185623b9a706c6731c1941164eb80aaa05f3254348855315a1407e6e586731b99405607a8022a023037c06e81ae947728ec4554bd386ce2f4c16a4fff803211b27c9c39109b93a8e75191ce970b00bc849870d17093e2626f90889e8b))) (q (q (ReplayFast.packedGroup 6 0x7c4102837f82a22962178c7b7145504662b889f481d3291c48e84f11481037e6148be0803f007c8748c23216a0044007923480f314fc14940619e2e085c6b4401f80c2098c2f880cf04c2180c03c840901be007c21180a5230632f425580e903e22f2408c82f1072208741bf43919d5e3b8476e878f1dbd0bc67d98f4f1f721e3c7db41199af635fc6be878f1a9d03a680b8ce2803f037c0308263003e31ec611814f09562b0c54781c10f922b040908118803f037c03c85c30c06098403085f1019e03a420f8c7b23460bc400f918085e345746718529179224f410e899081d3071413080610c0601e421385bf01be31ec8d18ce30a522f243fa80e90b861704302814f01c245ec64680bd0cba41bc1c7882109ae14bc05e814f187e3ea48708cb910ca2daa06fc0790c0609841318403084a02941f18bc901be351c5c440df80c201e4201842504c2180c1f18bc9202e037406f80a3013a029421185c30b82053c41988f309c619741788821078a0e42271c06104c2180c2fe860500f2170c2018423084a029404e80a301be03740a78b6911e6212442591f724c21e147fe8b4705a10f0e1e083c309c523ce0d08f3e880701e42e0860304c2018413185f1019e100c20f89eb11e62f244959181183607142c5492b9256457449e89911786380411d8f46932333d411d8d4e927b3abc6df8ee11dba41d476f492b8666233465281a291e7018413180790806170c2e086050bfa180c13089eb083e23cc19988cd0bf2068e27381a291e7107c4f58c7b11e614bc80b892b0af6496c35f893197fa20ca495c3d71045044623c811091e7053c29d8f27157a447c2948833a15e139c27a89f89047308c85648059efe3b5c11f8df8880701e42e185c10c060984030814f18460f8c5e484030f471974177469d863e447a201c2610c060f8c5e48c2300f20184131814f0be2109c4f585bf0a522e2420183c51092071407080bd104624f4479441198021f22201c60307c62ffc1f34133833a0224099436f95b624ac1a5893081d347141b7407980f22384030807918f627ac2aa82630b9a03a42da85b106560cca074c0790aaa17342da91f10c06098403080e90a52307c83740e980f215542e680610b6a31ec2d8832b0b6647c41308263029e3c9c4028991138226e434e89dc80f301e41ba860304c2018413191f1166a100c06f80e90f46351c09d89cb10661fd462e8410906727d41e983cd18c232f40ac87568f4709841318bc920de1fd402d8cd718c231740ac81570822299a201cb3504c620cc5fd8833184631ec59a91f100f20dd4301826100c2272c3d18bc920de1fd400b88e9139a100c484809320a51e8e4e58c7b06ea04ec0e28b1720fe27d405e918108061e8a419cc7b23e201e41ba860304c2351c90e906e81d347ec5478ac304f603a23d1c8330f452cd603c83750c060f9c1f18c4101be037459a9038988b01dc1ea4c41a3e22ffe0e284c3028514a680b8d2319be08f429440798c0609848f882051a8e01e44ea84f9139520ce80b883320a627325fdc9d5069626fa03cc079238a1b2c301806104c62e044168ba90e2223cc62b91ee975331b4620823917f52cd692e8f4880f3181430191f1170201e42aa926d0b9a16c45c18b3524ed01e6301826123e208146a381c5199a2e04302806104c6053c42483e707c619940a18b83104203742e6855300f231cc65e875709b640447a48c6b05ae2e2487388f31efa105c7bd4b35838a195c26383e511c2050a190c32101fa0a3a575cdf11d9a08ec79d407980ba335c6308ac100f1252e3538b349047208c79e8f7d083237c2178c3750266008c0d780fd05e1208e411904d1e7a159490b8dbd1d5a08f476648919c1222446f282391b91224611e823f1d65201640288331c0a1034701483384762242402cdbf08363b823ffc55324c10dbe5ff8ba90476311205dc0bb06dd1e8e3d18dc51b81018613180608d8b13f44a540618c061b1403081d30ffe351c419886f09fa2012437c0a51846324a3ffc3610a6e1ffa030c6c50b86170403086e50c0621bc7c18aeb10c62d668fb8c2321ad2bae0528c7b1846324c1b0909f16d521be13085c30b8207548e2919915a22082420c9e51f051b1603081c510de47c43728603065e09848c18b59096e131c362884124ca3fbc5754b59a12e42845ac81468d8b0684362927c9083154c33f8acb1042210493d4fef8d1a487c365926b07a5383e3d3910c90df21bc611926c90df01840e291f10c060cbc130884920e6308c63d907f24ca21bc85684b715d7351c7f74849898e0f9a3fbcc1f20c11af65658bb2828731ec839814b233d030e20d840d082e383a03cc159210d018613180790b86170403080c3014a0c6c424865c8187018409780790b82071463d80e104c202f405f8c1b0286324c8d3836122d6074c0614143825e0d8c89c814286370d9c23e836280c301e430180610846029404e80a306c617e413086bd0fee0c6c3028aeb101342bc27b84f51225018603c860300c207148398c7b01c2098405f917b101245e460088038a6e200a8d3c1c501c202fc63d91791802047441c480984c217040e280e1183602fc05e8605029631ec61185fd0b860d8c0a186bf0d4e469c213880907ae42b2404c57b1012294a0a1c363065a075c938406180f2170c2e081430846) (ReplayFast.packedGroup 6 0x241e47e84fd131522364ae844f1119228e45189e708ae228a44cc5e7088921ce59689d90b022caa437c8af089e293a38dc6e50e351fa610e88988c9711fc32540d98896036225dc4bb0fd121860cb9026909b06fc4da42e195b60b823c2c5b30f091b7604d9132872b1b741ca4847829e31aa2c5c0bd0b150ff6426801c82bf057c1fe48258072465240dc84710350c8630f832080bb01744124847803e00721bfc1f106fd211600f82649083087c9104789842e1e2213ecc4904f90ace15982b51cd920b6591844f11b906a60d48aad05fa2bd23fbcf4523511fd690481d305d11f8e3f187f50602219c4ef47f593820c0c57447e39342219c53f47a988f2448c7e9478f8a5a005c837476ba2d2106c6f9475d81fa06ba365c14f10c119ee372868c8c8f185c19444b3826245c436584b289c73ef47718d830c8e3ec222ec6191f2510468c5904709ea13dc4aa4347868e262a201d1110d9d0da650b882d14190d161988a0285c30d142014263923a13f45234261995a07146468ca120dd091e1028c25040507ce1818867146903a6646906e81bf152c2e6401f803e098c06f897901d2262c0e2832f1bc20d1c1a6833712e623f44bb811d06e6055c635884081bf007c130826301d2037c12382e1141a07141978de1146e0cc41a983731236055c0f9812f11d2404420841f3946a283451b86290606281450c917b03e6190c78f42e1803e037c1318a3704c6007c06f824706d20984170887308b90b865028a2b146a1b6c2618a31145e189c170812f1926117627e891a85c328d43268125143219ec0f987e2848f098c00f80df1bc203a4197836909c6283451b8353123628bc198815706e60714130876b098a28c41238c1920722c5c64680bd10b9091e5068a051432091c1708a330eba1ea422e476b81d2007c06f826306d2138c5068a3706a6246c372833102ae0dcc1308a05038a211c50c917b03e60bd478d44e3803e098c6f08a2b0b2a21242638691028e138c80e436984c6007c06f8369146a12fc517436984c6007c06f83688807246c1a98a3686d328bc25c8a31108a28aa166cbc907c506f651e84bf1489037e16680e9003e037c1a28e7f0f1e007c3fa80e90fee0c140de83690ed61d2c201486785fe0c143f54841a02246223fbc923069a296a166c60301d2007c6f0826304c21fdc166878e905b0d3448a42cd865e0b3408e8c6b19250b36197882d14ae285c614833116d20b32416c34709ea28423fbc2611092131c1f28a271792351a201c0e904c6098400f869322b6100c603864e8807178420140df81d20cbc00f89eb014a037a3fac6dd0dae296a3e4d0d51d4e3cc41078f088f6f1d2c83c41c1838233da3c7ca47069a24723c2c555083e17321a2c347068a2492349c32f23261e54327ca250bc313dc27a89248807281c527915f20f103a6074801f096903a630180e9003e28f427a8a4681d303a413085f1019e100c5e483e3144e135e26b85e11dca08646c245e18436087c69444d79f023b3410e8d668807351c5138403093f127c6c282131e45127e10f82151a7d100e7c08f7b1ace1504906437d8dba0df21d2cb83249903a600f84b50c0603a400f8de104c6100c4168d47093e0e945ac812f06ce0d8460080bf169d127e2018d47105a071400f8de104c609843279265207208046008366880707140f3901b184644821d2c26304c2080c02d836706c2055c47442f18b82170c42041259d5228d417c8a1c81d3180c00f80e9024a25ea0e8ced71f4608746b940e983a2049407484d7003e3784131886709c6324c201831a83a303a41318261038a04bc0a082c724c5049600f84b5024a03a400f8de104c6074443383a519260c6c2e0865c83a309840928a2701d2098c931412581d2007c6f0826107c62f240928d47093e219c4c582e909d613f415e8985155223f2092c2bb05e20ba2074c01f1bc2098c09285e103a221bc5ac8363023e045c1b9886101d23d220e8c5e1024a074400f8de104c60e9c4378b5906c6045c1b988611e9205848c945e183a2289c130801f038a193c24f41d1803e378413182610bc225ec0e881c510de0d8c1b98b59058e351c8bd80e982c203a2178d0e9184507462f08125096e135c1318261003e127c0e2864f03a20bc2327cd47105a080c8bd800f17391786130801f07c62f240e88d47096b260427a898a83a3071416390d71846415c29181d0893f25f427c898a824b007c6f084e30bc2289c26b826304c2007c09284b51a8e25ea092c3e507662f246a38979131225d48bf864f0ede1e9c0e28ccd215a260c09284bd093d178600f8de109c6135c00f86930bc60f9c0e2880d206e321c6fe85e08d27135c00f8de107ce071440690ad212e051c81b81a7184621946fe85e100ee241a2f0c263003e0bc63fa8c0f156a0bc226bc60309ad177e0a086011845138e40681c5215a051c611809d10c9135e00f8de10dca135c2e085c31f060b2c5ac44d7803e378429484d70bbe178416591b709c5178600f86e523e2135c2ef84b704c607147f787f5181e32d451545df8dca007c6f082630d2640bc32b85c10b6632f46078a2b147e2c9451e44d7898e135a294c5df0bc21ff460a44e38c7a1af226bc845003e378434891dd225e18ec32a923f103632f41f287f71775100e33184c8878b466c2348bca8723)) (q (ReplayFast.packedGroup 6 0xf868618f5880fb1774301807d0332051c1f090ad20fe00ec25991090c5a19f4924407d80fa180c2ee88610dfe0f862a5819910c209bc13481c71f32052433e8cc5025a4924907825a80fb125c03e880d215a04c428488e107c101f630185dd003a06641378c0b00fa125a259c17d029e1802255c9db09722762160c1d504560ca4432828a833306640d3814883a3075401d807b2396212c3ea41bd931225d417b89728287274c4d882f7133d01760a1805d028e425c0e88265037a1a4485090811a8e0934160886309ae0cac66542c1828e40340df811d029219245e641d18286099c0a39097038e3e6437381bd0d224284840888b1a8d06f602e84968287051c0b2814303a2163c13282c1049a017484b84b3025e403491681bd0956135a259c14303a201740de909704ce163c16084b3003e18e62ed8260896712cc84b814704ce01740a1858f04ca0b0412981d1155e1a3c1269185155618e48268b2510c621b43388b088967425c0a3826700ba050c2c782650582094c0e8868f0a6e00ec259801f04c23efc04e91428967163c1608aaf0286074413282550a6e017413780ad0c0a17042e184b316191dd64338ae3060629f2347d07b16190b060a1805d028e2bd46a390950582047416390cf037a2ad425590c88b1f050c0a381c71f3205240968c610b1e176c5e6458fa0e2050c02e8b0d15e9050e787805d8b1e050c133909700ba09842bc83e480bb0174132858f04aa050c13783c18c0a0f022c9cc6b19e5163e0a18bfe83e7219c0f98a0c8ad3286c17c8a2e8287050c2b7909704ce098402e8a3711ea050e02e8143101a1a3a0a1c05d028e099429b82670ad2165413790ad038a030409581430086308c011885b013a2eec80e92488287017429b85690b2a09bc13280c10b26163c5e890ad026207140a1858b15c915a602e814704ca099c3ba854f0c0609bc2b490ad038a0304611885b17751dd63ba85048d1f180c137407d8b26071c0a4812d1f32483c2c785950dce2f7409581a520e2051c42d8ae502fa2a3c134807d0ca61a3c1658ffc951f05f409581a504b63ff4165924880bb2be40a3805d1f0e2a3a02ec147038e052402e804315f2164c2ca853720c6331447082de80fb01f45548c5480bb2be42c981c7029204b47cc920f0b2a14dc37381a504ce19f466292490d1e096c6ab865304d216cc554805d07c131ae6fd821d1b79287618182f514392be62ee8af9151f3e645474c618dd2097c1c3820319ca351a56dc1d115b5314e22280cb2205312687481d107ce31064ea84f5139d050e0a183e0987f05f40564c3982760f344ac857505dd2f465f98bd104b530a66808e2b1c26066c6eb4c258126024443e4c1f9f7a3c2411f8e2a981f10242e54c0b884a172a5c5d17d0f712bd66738b8b15ea35124b6c5ef12d92e2e10a82131b4d2bd610f82131e611f2612f83572391136606a889a83a3074426c821b15e90f0600f801d07ce0f942aa8bc90782437c5c5844289d30a44374810d0c061f2400f85f1113624240468e2b1b92375c2748d009803007c2f889d3131e226c4848c0b011a38ac6e48dd72436384a4b6c0cd04b51e3e6b98ed71e363e8c2a1878889d3150c0858565184d08c64b68ced043e084c6ec422f849a0cec13284e904621e3c11743c187ca0f04557894120b101860308f8a8677093419d4bff95f2351a5f0c35704ba46f25ddc26504de030412d4b9d805a00dc6874b699cd63e2c7d385f71ec52d6662991ce92db37ec67982171ba118e626b904d12da08746de823d1d5918ce07c828e886f18e428b86328163477c0588436968733140444b3584be2f22592cf9d1ade087476a4afb91f20d9a57cca2707cd0ad615a8f7c95eb08646d34225844a426a574ca011e152b6e7d18d731dae144c893810a9587246c5b54abd84a231d2556cf9f05463b52554c5e70c592a3e8a98d46950305d46464a7f803e22d2133c37104cd299e3738a6694eb26446ab4a678dca09ba52ccfb51d99295676b8f7f056a3e92527c0f90519293637387828ed71dac8b48f8492db349c6b3823f19e5223e2f3843e86ef223c22b896c84cf0ddc132c26704c912062408485149929168528442923714cc48d457b8bca007c00e85c1103619740ff857a948317f43029260947f05ac5c24a31856a32aa45eccb11dc1030e0618a31117928de2ca826e8ebb1d74226845711cd28d68f68eff08f63c0a14ecdb1081e39ca133c01f04cd0a6e14e829a869b233452b8a2f069a247a519c25b220e321a518c41d227928ae30285c324c10fe61de83f90a7528962e086a910410a1622190de84c712ac131415b82b60a12349c8cd0d2523e60bd8177035d1d7647c844f168503e607c875c8f5330e424787a8942f1fac50189a515f626aa502c97b148a160452140fd98fe185c07e80f914ea0a22501c7eb133e160454645bb8b6e16ea4fcc96508ae22224d4c89508ae26a24f5d14f24a522f670884151f8922e645e8457089a22e24f3caf92251277e1aa8349150124ae49588ae86eb0dd432c8b82930b26142df49dd9322426a4dcc37522a913ee20485f909f526d67e384771f9906b624881ac932314b4292859a930b4614821495d85ae3f0416a493d89ee13d44a7492b88ae2952311c6c70d82188c2f3492588ea3fd2491c8dd08ae2caa48dc5270b8d) (ReplayFast.packedGroup 6 0x96a47ac013172d1f5640b81a8819303243ea41bd837a28743f582fd14112246063885c9117029c04f884a90fb23bc17e88c290e304f4433c9d722cd163e133858e90b7216c4a344e39c0e138a1b5c01f003a079c9208ba320be01dc1b5464b8ce614fc32540ab807a02aa431cbfb12f5216e7a58c089073128c5be481792e2203668982131c7d199685b89708b1f1b9433f83a4868f199419ac58f12e60d1c4bc40058522199c31e82c91a8e2b6c1328bb3048a2b2c20483351d9e3a840028ed8900b1cf444780cb07a51fce36b87f28f931dac3e447fb984a242c046889c868324741a08a208d0f1a1c02e413982721fea116d183045a47ca3fdc0cb191d1ebe4b78e5f091639b237fd1cb23f21eba345c6ff0d151f2600f85f10d161bfc44e40c3881217342d980c282670694099467d9f723eac2a0867c8f1f34ec10f82131e211dd627e887c815702ac00b8c448ecf43a46a346ff8ece1dd437f47898c0a46642b887fa8eeb03546b48f1d1a791bfe6798df3005a1bfc6e847679aea03546fd46ff8aca1bfa3b0c22309fa265a394caf1166e0b4a37fcdfb171a37ca375cf9d1f0a3c646b785410f11197e7c08f7b0a82197a2c7c58f13920d0c4d546a189fa1a3e47f8223120900360a8800d19023c745d2468b9f363e747c28f191e3a37da1afc35f145919f67dc8d7f1f562e2c79046659f02359c7bd8f15005a3bda32fcf811ace1e2478a462d930227cc4e288a1189a278a2c7c35106962672175c6a5007a326a116c22d1372197418f82ea8b1732d44bc457f870e0992274cf851d3e3b52271cdff1c16374c3458cf489773e2c6b4821d1d9d12d68588584816b14d48a280b5132512c66bb82b91a1d12ae30c8464892f125c15782991a49125e6b282951a710f06168906d05ad0cee3ba89bf133e0c044e9432d91a6113c581432989f2275217dc28d05350a2e184876103c5024e145809301222222145c951011a23720f0c89b011a24220e8c25f0f9241720ccc37f01d106462c88c38823f099c3ff407d816e44da02ec14700ba01f40e8811f0332053c0c8828b120d06668508691059620e40f041918322007c03e811f0d22154c83481d10332425c2ed8cc504c22eea0c8c07d023e1a440a3801d03220b2c0f04191803a01f408f814703220a2e08e81e18d222dac5ea902f1235064600e807d023e1a440a3908103a20644137902f0b8216d40568890832301f408f814703a2017400e826f205e32542e085b30cae02b479480c30955047e0e8807d00ba051c08f897913120a2c06790ad025e04c44ba898305f612f40f08d731f4606445d58ed68517017408f88930516017408f898903a225e40cc8861028e425c83d811d1306260425d89728517047c02e8906823f074403e819900ba047c00f90ad038a246c40885db0b961bac09781310cca125c3948aff2341047e0e8819910c201740a39097003a0ca4672811f201a06fc83d811b023a05f44d788710e520d84132822b1e81047e19481d100fa01740a3909706ce0a2c4318363023e045c15e826f04ca0cb4394833b025e433c117922c867717c403e81d10bfa0994430805d0676096c1e08ce28677074403e814704ca0914672805d0676240c3c7432d8332051c84b832d0d7e1a9c35084b0865b18142fe801d10420cb45c3865f0456206c0118f29102e0f9c4678ce119450ca60e8807d0332218402e8147212e0ca4806907b023604744d78729216a190c52a8cc913550ca65c4828b1c1a154c520847285832ab47af428b922213f44fe41d180ba12d403e8199028e0a2c08e81d113ca1a420e8c1d1003e007416041d1828e0a2c08e864300ba41c4394811b03a2071c0a4812d1f3201f40cc891b0bb6172c104866508120ca48c88a17185e3fe46d48fd51f4a3ccc4e989d10afe2e2a194c3e70aaa0e148d042c1828e0a2c02e90710e5207441ac817d023a046c67281c702923e6403e825f223e3d0416f922b07ce050a145c28b003e071c03e805d1022172c24b8ce28517074403e8199028e0a2c34882cb13c90a2e14581c700fa0664430814705820f9c0218a7285830174671428b858200740e38149025a41c403e886100ba051c84b88650e52172c194828b0aaa107c5a143298b9601f42128c488583051c0e88ce5038e05240968861033241c47cc807d00ba097c10182c1065229cc394804307ce3002194c1c7028e0744430819901e20eba160cf99038e0524096825f040600740a381d119ca41c403e805d023e0d5c394911f058213a416f922b07cd0b06056842505170f9c67141d1828e21840cc81c701e23e6403e805d212e2f7442b83870d6a246c0e8811b023a11cc85a828b1eba0ca43f589731356266c19f8e0c83a3017448381c7029204b47cc88570bb6082448d85cb17ba053c0a38861033203c4838807d00ba074413480cf092e33841e982c1212a034c1458f5d135624041aa84e28583017403e814f0b96125c67080cf0812052409681470522047c43290b5232211cc04e880509c6274c614823f15d107460e38149025a3e6442b85db0412246c1c386b90d6a2f740a7814710c20664078907100fa425c12d82c1198a07445dc828f0aa615543b382d107ce24ec5018c1e892f051c2c5849707cd14261658642892f010c43841d190c2051c0e8807b038a2b92187c62b061d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42f4061880506be02aa062c603001a007c00e8529236e1b943948cb917ba001402e84c7098a0184000867f074a102440d8a2522e6271c4ac83cf217a00645d19197199602ae00f85f109c619f4092832d01aa13dc4424005800a0d6c00680ab0c0601742628061003e007429486e5018a1a3449f86530caa206c0d490b92336050a0d4c35b219606a42ab8c05231d06a654d8904818b007c00e852901560dcc02e8bb3063223fc42240058c06003400286e5018a1a34329865510360174262811d0f2a007c0558061003a14a40a1d0e704ca13ec47f822b221d031600f800d0c060174002813f027a04741b988670156007429486e50aa619fc5c18f6114a61734301800d003e00742949173084e2114062840707962192002c603001a1b9400f801d21960014346893f05ae195419585570b6a417a002c00d0c060174262801f003a14a41b98bb30dca19fc7b0861d1706154c86580ab02860b0c19281a9000a061a0d4c603001a007c00e852900ba131c262806100020dac43181e109c5050e1678265063e23fa055c35717b902462de831f0d762d1a030c6031a8e003400f801d0a521d9c0b290b50022018404881bf2312062c482409180c20034301805d098a099c00f801d0a521b946a390b50026465c3b3823102ca155c0008c1901223e0c40b85c1012615a2048c061001a180c02e84c504ce007c00e85290dca351c0b28cb90aae131c0008c190cfe0b245c1849f0b9a417c8b98d35138e068c466856880c3180c3b382311a8e155c006805d098e1b9400f801d17ba47a40f48f830b82216a002c01d0d4a24ec62d4001803e099c006860300ba131c25b806100021b9400e85f11882351c84181650aae17f413281a90b823e0c00290c9030e098a030c60300c2212400640018c060034372837117ba17f402e84c5098e02ac0488d47046206c40b290b503d20a4415d801300010246006801f00ba131c05586030be2226c4bd81d101221a2a055c60300c31d9c62040598bfe1c6a026cc2f124e1faa006c0610c0617c4055811d022a42543218d47001a2c844ea89cf009a050c19d90cf0fa61ba440c861a809b3e347d38f1f1db613fc90d400d8c060184055811d212a01746a3800d00b247c402684f30fc501360df8ccd0236047400f801d06e2215c54a817507c6013444883d480b301840df811b023a180c00f801d0b8617044a383e3135e0dc442b8a9502fa016425a8426801b02ac3018061023a425402e813d1a8e046c08a81bf001a1f24321801f075e2e4482291471752287a006c061037e180c055811d212a01746a3801f003a17c420483e3068e05d40be800d084e3d2402684b5810221721a3c60300c202ac08e90951a8e17c48a38346815702ac0308403837e330a055c061037e432c85e801f003a060444586030ece02ac0f384f3080502ae8db8061037e432c65c9029217a04ac00f801d0302222c5c091f10c0604b481c8c47051e32e400f83e318e63ba492380ab16ea0b5203eca3d15be2bf44698b1500fa2c0a201cd470503423c4ec42439bfe105c702416182c24944140894a845b113c4a441d19bf637cc6798dd10a8200b40278565096906c68418d468353155c84185cd0b6a23fa030c061082101963fd890680c301940d48061003e00742e185c1128e240a0d4c06103a104966c28d3f1e3a35e2030c065003e00742e185c1128e18142fe81b10c06351c133823104ca059485a90830022004c14888ff0316049415d81e90632100c00091970fa900067cd806116d23dd4000903e824b180c6a390b50026059402e81b10462099c032801f003a170c2e089470c0a17f412181251556127c44184c3045a28ac8cb8d130351090e3018d47210617f4302816504ce1ca485a801300ca0994122805d0be2197c2fe8263098628ac332869280cb0194121801f120e1c84046891309ea2432121c01f003a170c2e0894700ca074402e84b710ae0cbc12f83710bfa06c43018ce309860f8c3508a2b07661e240ec908305760d5c3a489070d1e1d8412189bb135a383c3a346a180ca074402e8857038e097c1b884090bfa06c430185f109860f8c51587890dd61a843ba8c2f1b9a3854716921b1bb51dd648084fd13551dc6452889705ee2252350c357057a241c3a4868f0ec21a844de47499bba37a46e78ca91bcd1c863ba88a68dd70504095899683a310240d88603003e17c434588a709ea2282032c1c704be215c1b8801f003a170c2e089470c0a17f40d886031a8e08c40b290b52106074415d81e9219632e4009802505220d5c81480650f1e465c406887d0dd6023449c822312511bae48f837b89fa295a116c0d51fc101960e383711972432c81484091f3601845b48541073e00063c08721232e150440b80011a1e250c6b840018a82085c03280011c7507860f0897a8363007c05684230b8618142fe86030ece022c00e899b0362065c0e39247108a241c122825b1712088411682410e921dc4481801f0be21bac1bd87d89337099c02e801f015a23d443890cb197240a44cbc6050bfa28ac8cb87a9215d264e1338f4892df26fc4ea889b12f631344e644e5a4161392098c131167d0c064bc8989060225ca01bc037005a34424a3c65d0fa524ee4458c92923b0d8c15e8bca922304740c3490b909642f203fc07f176d241613288ff996e) (ReplayFast.packedGroup 6 0x47dc2e540aba1960dc40e2825d22f6351c055882723ed0dbe3758f5886d300b4902434186de0da2006c341001a253c19f893686830d04523481d9cae207240bc537109d203664e825b12da31e23ffc6bf0d6a46ca3fdc55517e5040e0d28103018d1f8e36a851087470e8c458439b8a820e6a1b7c9df06dd1f666e38e27057236ca062c0ad007603123eac26723411f3654b844f11751f2622789e88f77099c30287fe8f4724bc22788808f2b344c8b78060831b25dc4c58975031a2622257c795128d01b6257806c8893112422a88de8f2b0b7c885478f9a2239e410e8e328e4b1eec16b46eb964a1bac6cf821b1a611bae10f82191e011a96301902e8cfb0f8c5e480008bab39e47198e491a2236c42a186a08b731c0c5ef45018a86322c2c3446f8ec60c1a1aacb3b11de11445a84347868e0d52230c2ab0d863d7219cc3d708c105be369816e85670854159415b803e1722010c02102b50cc619c833088d7027c87a43ed86b244b212cc5b904b10efe0eb9014874b07548664377803a007c434436b803a007c43a4353803a007c417434f86e642fa0a9c1d302a50ca635f846a864b46dc88b42df83ae25020d1c03b189d05be228913e81930dc487b40238046172c21182690886099c21285db140203245d18c7281930074445809f18e6032486240238b96008c2aa83d707ba0e9c20f826f038e42d4625843f0986007448d8113198a2ff416f81a3056e05ba0d1cc93064a3d7445c81a2856f140434d41a3856a0fb20b7c83309ae19f4601816f02ab068c663402384d209bc0e383870bb61ae4011908302ca2ee447f8cad0281008e1378a010bb609a426185cb003a008c2138155214a09343ca8d471065055621381c7070e1ae41b884c3081200741f186eb20ee0fdc1fd81f3077e2b84644886502aa0ad41a782b7106505560aa846f065228420aac3a509ae0adc1a9891e8047071c1c386b90986061c08d811507c6055401186ea869f42a449589f906ee0dac1a78aea86d70dac15382af0f1e2bda2e9c5d30baa1c920c2c4ed13ed0556896818502aa062a1d2c98b11fa0e944c4469b8d36115c87140238bde1a94011478f9ea208ec773413382661e8a3c4c7ed05091a961df86a48ecf109c1eb843e895f06740d284ae85db1974176450189ce14043ae44e7911a115c273888c8ec333f410e8e2483bb00c40ee47479a8e228a1a9c34f06a6295a1a8caf71be10d0e7d58e9f1dc10ce61a1833906a22b221bbc74706ed0e9631483a48e8f13f42768b5c88f716cc6ab446f942a115c454428781ea2d8423d828685db04cc176436ba03e0dac11e87471dcd0dae75b8eb4856f0c04237836a811f023c457409181221b3a15ac2b5056e20d212cc25918351d0612b826a856f08fc11c8de2856b371c758823d1dc10ace3398c6485570acc3a082ab20a238ca155c2ab055238e2159ca5905663b6c15b8e30853f0ad414f82ab055e3b82166c2cd1a8d1d266518749194d1cee109873a856b0a7c15a8ed48e9319d433c8ff28e8f19cc772432ba2360caa3a0c2ad054e0abc73d4729a3ca3f2a390ce8f081e36da38dc0f9050d1bae83b90df04b502260aa808888bb14bc479845c8bd71cf422085eb07a5138e2718a8c8403080424784771d2119962218bc90cc91aee2f3873c8d271a4c01780351b8d1a4e71b80311b6511d6349912484033a5423c8fec82bb3e4c26f820102b909d623a82751de214fc77746a5818e1112011c023018e461a031c02b00c51a8606a872e8d2705b40b78db28d1727cc27589ec8cfb259c330c4f70cc113fe27f845320050a1614283e282a307c40a8852f17e22cfa25ecb2d097a2c9a332c441087e032c842465fa17203dc2978f268c771284234461d8942437a30dc1f10406054454087da8b7b226c22b89d08b1f1d7431488e48493478c12445698db61b5436f8b5e818f031c659452980ae111227fd005160113ee07c8b4689cf113444344e388ae22d21d2c353074912d668980610f9a38fa257c0890269127e5578207137111ee30f915688eb09d42a385431fad0e967738bd91f590c0618083a488df08741af43cb8c3242e21b5cff706d50e967768ef086d73f4423b8fd686bf43046c484771b150d5655284eb153d06c62378355091606c21aac46f124a3f521a3c4e709ea2a9a19ec4eb161d0cee0ac84de863f470418f4329946a26d2192c187214e1b0a18fc20522f60c841bf4301891611d478342f19ea63dac7e287411f8d08c60198dc6845716cc6dc41f3a30a2abc4b641d192da2abc81d41b188ee3f3a0d4c8bd14623c0c15b8e36834f33ac10f8dca825707f4095414383e60c02095c12f109a42f2092c85d217903160bc90448187148c296852f0d86442a006c33d06aa2b3a000c00d0c06017426380012106351c620406199aa436c74c847b1d010016372801f003a0bc2000c005001a1b94301801f003a14a4000806106c6324c0d3812b00ba13148cb81a5023a131c061868d0ca61954257881b088a233c3d4807c8187324c0d3811d00ba007c00e867f0c76163c512888b186102ae19490e680c300348f4805d098e01846714001801a01742638061000204746714001801a2f74002860300ba131c2628061003e007429480010dca30648db8729018a1a3416b82d30caa155c2348b471036417c09584710b66)) (q (ReplayFast.packedGroup 6 0xc060eb8ecb0476447c79c42cd826e3de40eb8ecb043a150c5e48f6f213a09a212ec25d04eb003442c826484db075c76580350a86087408584950b721cca130c00d022a23d212ecf65026e3de40eb8ecb1aca150c6348bc904ca01747b7838300a22dc472d817d046700344384205801a09a209bc56f040a180c2828bb5026e0992105c07300e2082c7b841d783ae420a105cc991e7107ee513800083af075c8748dee83af0a440fd8f3903ae08f47b4820b0701089603587010e16270a105ca271eda05ac20e848d00061a0c3be839c83af075c0fd8f390aae42d46b28025001a01c42e385cb0b4610241348245044e3dcc3a180d51855075e00f8f650c0635947bc81d7043e224a0fdc557045e289c0fbc0011989075e06a8f72838b15943c590310df61cd43e081fb03c60bdc8d241c1800209b20dbc01d0026006423883ea81b32a1453e88b501b22a2a08cc4a7023106d664d8268830b00c48f3810282e3151c1578ac703c5054637285950291023e0478a48829b08ec7a141218242011a078c19f02ae03c20a5c00d04dd052634686530caa206a09cc5e1123d04b61bc8264824b0af480c41038062401a07cc02b17dd03860ea884b046a08cc4058b4e817f0934117905c817b2e7c294820a815f290c22b88aa814b067c08140a38bb6331413040a19e9a3bd204dc5db0aaa204466291f480f7129455f40619ffe0f52006c267001a071405e80a100c204740964061801a02f403080a30136028400f807b10d5028e05e8061001a007c052814f02fa028c0a340a5801a02f404d80a501420714300812510d602bc05f81a2817b018400f8a7500c200340e28c2318f623a40a4800d038a038405e8c23003e131c0fb812480c300340308139023a03e209cc061001a071409c80a101f204b608a812c81f324d407c413980c200340e280e1184602f405f89350249018600681c500c2131c0a3811d0236045409684c71045018600681c500c2047408d8115027204b6259812c827307140a580e11982218429b88171056190440f8353106220a431582f7089a3e7a030c00d038a033c0a38cb9028203e40e080e1108e00540e9852b03ae1b74819806106ba0992096c1a3075e1b2a07cc00d038a177a078d20104b50036006805c81bb39847ca847f1f210326616862713550216042835f107902ae2918c4280f714c4295859a804329140f9400d838a008406e800d239604e44db8f4900f62af411780f10156306407c80c917c212d2078c139004200348e580dd038a26dc7a490e9003e47cc855831d08e60b42064d0e905a102ae8e5867f0d0a2ecc19186fe813b11dc7f5400d804203740e2801f001a152c04e803b027a099c07889d718a21fe4263859a813b0034010801f013a089426389dc813b007c8fb809d0147131c0fb409d838a007c04e80a323ee1da4298859a80930f748e1400d804243a401088e1038a007c00684c3009202ac12e8387059a1ad42e5891b084624c2055c00d0986131c01088e101ba007c132812d007644243c48d4717761b0448d89308093003426182670042238406e81c5003e033c055825d059a04e401d813d01920b2c4eb829104ea061448d90af00922afc18041398042007c2e5881123ed02ae00684c3098e008447080dd003e0994096836724521e246a390af123a243a006c4b7003e04e400684c5080a30545ee8bbb193a098c0da400d82720084187803b221202ac06e84b7038a007c264814d04ba0e1c35c85db0e7a06dc6a384d7040a301c006414d84ca110c0db86eb09ae1ce456e8349129904e6133802101ba0c3c7a4814d038a04f44eb803b22120414055808b096e0b2c15e8139098a305449f8e430e7a054412e81850dce2ccc1c88c7c82a31cf4197801f02e104e6055830f057a099c01080dd1e9205340e2813d13ae03c404584b7003e132482c832904ba06141c281511a8e04e40db4329857a41641978105003e09940f9817182e20dba187c0ab0042071400f8cc3080a0b540eb83708157099c01080dd038a007c4db903919861014055836705560c3a030c4c30a7220ac3208abf00c104b61f181c5207205040968265155e28ca0a8cbc90ae60e440a88328836b135c195417195ba25340da81710e461db48bf43bf9f563ee46bf8f2103363df2195c01f019e327c1f0430f925a13dc5434021804241cc00f82e981822802130c14f065503062a586810d124682010c1c501c2030405e9181038a038406080bf017a308c86b814b20e631ec00f8265061e06140de8555008600841df8260837b176c63940219846435c0b28d470986131c0e280e1017e02f4915855500860efc1748020830b0ff44324021838a038405e8c2321ae02fc1df81650182052c63d801f0c86048c80981bd09be00840c2890f0e3106163ba86b105821a3c0c284ed05ee26ca010c5db00410c3e61190d702ca07140a5907318f612dc00f81b70c72351a0dbc90913a227340db844684c307148bd82610a5a1fd20dec98111fa26244c18973130e06f40db830e896b0c5c1b144058aa60e4e13386850cfe46821afc4db08090d0609d8c1909910bfe17f82f5143101863ca8e3f12e2344c030806b0dfa1c143a987cb096a0acc16d839286030c045f6835e81f3020c07c831d21a106a615a847503522452170c2e1068106360c6897286e3) (ReplayFast.packedGroup 6 0x4dc74a80d51786040c74540778422007c68f82070bca087474a889f082e01dc8328e82840f007c23885e5040e0ca41758e388653081c68f81370423180c74e42079a3e093472890e91c72081c73d823912fa08647364207a1d238e4129824d003e347c05685e517d623e43018e9d1d2a087444f807703e641941718e9f1d0503e610c80f88207081c0818e9c840f2fac3018bb50fda081c5a4805c82070844081821b1cd9084611d92431ca1040e2a181030e661c343bf903f1d060c8c20f82108647022c7478721012e035468f42118aaa074c56585b30d5e181424f41c58422150c02a81c508690c768748db6826f391474a8137063a3a0c470831d1d06150c0158db70e42035414985f10d5d04de0158e951c8a085c2b2854303b2013c1918db701aa0a4c65f86f300ce17c4728823f0dfa16d473d875303f2091460681368647391474a831d11c23a0a18ec02b042e150c027841723f90b8e1718e6d06330a540244287a4aa3c0a03cc0d500f109667ad8e2d04763c320f7c19f032e060209dd05905be04ea0e0c55300be15e41e984a707a22f1c0e98685170614ec3098b870bde2f220dbd03520620144215896b076d06d664e896d21de20320d0c2670342082c02e41a1823a079a0bfc0fd0f06451c35c81b481fb09bc13285e504b5036628e8517043e2dca062c54b0bb603042cb407d866229ec1a2833f069629e202cc4c7028d001602e8005001a131c02c811502ae0dcc7a4811b10160eac08e813d037e031480483ed00fa196489c882104d501f613586e5000206845944059801a06fc26384c5000a01f406c815706e606046238183223206dc8cd835901fa016464e89f51832320a02cc00d037e1314263918502fe41ac29685b7207202f402c417f846e17ac21f91130e8103f68cd80fd02fe2f8c040417f963631dc360906b087d03f61b991f113e903660ab837308d206dc23390b70d4e2f2c87f852f13ea2612040c43f04b2110203ec07d0102069485e4081898a00141b981bf17022afa03ec005001a131c0ab81bf19722c5c0c188cf06b60d6419781570302466c03e820101fa07bc40e80d9141d016600681c0800b06fc006801d01020a1c560888b02fe001400e805904dd0016040800d003a06fc1438ac1111605fc1b99189000a09ba02cc68100b10a1e65c808182ae0dcc08a811b1e92202c18c84c7098a046c0ab83731e920454405800d003a031c040811d037e455c42f86b5050e30640d080e8863304f40df807f230102060be919d010216fc1e28407071e149462141a18c9243820cec19d0342263218bcd770546356a187cf7d1f7219cc7dd4301806208ec61d42f7843e2f12136c60b077107969268b810b5e08cc62b4099883608fc018842b00e60264383870d206a1ccc1f9851503c908ce2a986bc844f234c57e8b03089601f206cc0d9150502f664e91850179083610e923b101d075e242816d000501a60348268826f150c0248269019e336414a886d00d316d4918404983ae3b2c0248f79026e3c4c10885651aca150c034862f0dfa1c143a987cb22ee161c17b8f64809301241068f6e80c7106406a8944809304dc7898d65009e075c765820f005601247b980631eda089c03386fd206210d49158f70844f018c7b6854f1aca3dcc0eb8ecb005604dc78980d51bde3d9463886fd206210d47fd8f7080c7359409b8f13009e075c765820f00c5083609b8f131aca013c0eb8ecb041e08347b680638a92018c912420d8092153c1ec8c4280c7105c7b940499aca04dc78981d71d96083c0278227081201249138f6c8093396c113841f1ee2102409b8f13009e075c765820f041a00d47b984851eee01246f780d500e605ac04a87090d2a018a113c20d1cb6089c7b691d307ba12147bb4227891a396a106ce5b1ee604dc78981d71d9608341368f711aca083c02782331eda153c1ec8301209637bc06a840f044e08ec5fb8f3886030f642a78f71060214346f743018812153c09b8f13009e075c765820f1ee60354113823b1e72180c662426d9aca09b4119841f1ed909b61068c691aca08cc7b6854f07b20eb400a8420846704dc78981d70eca3b2a113c035177a025a106c603041a3db41138f6f1aca3dcc09b8f1300aa396c34f86fd206210d43578f70844f04dc78981d71d96083c6b2420d83ae3b2c72d8035026e3c4c2a483a10f021cd47b2820d0de1073602891fe826f07347bc856f026e0954634805d0a0a2d243018bb4839b04dc1268f3903ae3b2c6b2821d060201747b281cd047637bc1138e5b05aa0ab4136800d02c60d9c7b9825f1351089e634817d041704fc11941cd826e093479c81d71d96359410e830100ba3d942a1824518ce10b439587330e5a1cfc3bf8755039a3dc44bd831712e60b549148def0416089c28d85ab0b4e14042c286d90cd609742d08f6f207e0c3a18bcd65026e093479c824503ae3b2c216872b0e7e07347b8872d0eaa1ccc3818f65043a150c63382ad1cb648a46f7820b044e146c2d585a70b0e161436c866b24721682180c1d71d963da41688f5d047225ca166c543043a2354216425d8a86087402880f8826f359409b8f7903ae3b2c5e48f6f04ba10b45d6872d019e0b3212ec26504ba37bc0eb8ecb18d208fc11d83011ed23ce418b831907060e140cc42cd8eaa0b32187c3d71ed9))) (q (q (ReplayFast.packedGroup 6 0x18ca060c26701810ba613382e8818b099c062407f84ce01fa08cc2670231079613381e48467099c119407b84ce01ea259c2670e3503a613380e88123099c04843cb84ce0f2a255c26709f50dc613383708263099c09844a984ce12aa252c267232d127e1338a4e892b099c3ff447f84ce23e223ec2670b7511be13389e688cf099c930445384ce12a2220c267212110ee1339128886b099c83d415384ce054a216c26713c910861338570883b099c410441384ce2eca203c267170510161338b5a87f3099c570438984ce21fa1bac26713ad0cce1338618864b099c59b431b84ce2bc217dc2670d9d06be13381ae857b099c5aa429d858a40620aac15509da32ea03cc48d00f10a4e157806884ff09fc7218293017109fe14e8bdd04fd0a761498659053a099c373837505261b444f28b76853b0c6c00283608527099c60c8e430cb20a4c0e38bdd231a0afc15e8b77064a097c174429384ce196461b8e43001a00740a586e505260b0c14e429398320a4c0ff826485270a4c721814b18320bec16b86e5001a007461b863d10a20b7a17dc2670cb2052c3728e4308fa30dc006801d17d20a763468b830b190a6e199864e8527390c15f827f8cb2003413786030cf509de1338c95046619ea103c8ef08ae2d420e6c3f90d7502068c285bf0101066e2f1918518a501e62458068806f344403c8db111c239bc73a841700f236c40ce90e90f1e39e42a08037178901e60ce8e79029e01e47198557040e39bc2a08e7501aa40fc20c87790f021d3c81a8705216a420c0088e5d00ba0a4410f819b1726073471e80091ce22f9c55785791c920b6414985b30a76182413f82771ca90a4e739866523c6187483e420780f2289c7194079840e067473c821d03b2022c73a80790536175203cc29300d20674103802701160bec204829d0ff616fc2f8824d00f10bee14980691cea03540ce8e79040e155410e82fb1ce6040c7388cc5033a009c04585f1248601e217dc00d083e2272149ce7501aa067473c82070aaa08742a181d9004e022c17d85d5052639c45cc81030be21abc73942fb81160a6e3c2829c8527067473c829b1c7a0a4c2f88cc4853716d40a78be70af21f0c041853b2236191a103c19d1cf208742a181d9011639bc73a80d500c610645c98e3d0baa01449218e70833b099c30182068333095488140379c6600dc0cc8e3c806f344401b83891b6100de6888e3316ae1e0439a810b043a15f4067877b0eaa1de481a8549006e0e640688e4905f62e3490a855f1ce2017c0ce84231ce6204c6108e77085218741f383d0833b099c0688e49052202b423884050852308473985b30eae067421d8ca50c0a21fc926829a880b017c1e8906721bd0bee72480cf0be206747398c2108a239d20cec2912466108c3ab801310aa495c65282fa833334443648aba8127099c126919904ca0e0c1c2819d0331023e049808f027109b639887bd04d90ff6621852723590fae2a0903e87c318548d643d98942482a1e9cb57073e150476c43c58ce6087c5df43b989820f921dbc0c708810eb60b684ce842f085c77b43ab890a123c23c8ff4874338440b48faa873b003446740799b6239e473a80791c790a7614e8e7487230f742ae438981aa39d21c0c6370fba0e22081c05102050dee16c846e8347099c0d1419d833e0672105c26704150ce60168c70849f153c19c417980ae2dea0b9c5b5049d02a601d80a902f2099c0b943738bce20120aec1d302b90dc641c919686df24741b342838b8615ea061c53101850586141816086bf115422988b5003e2a321a4ca851cb2113c53f43458086404a19fc4771a350cc68f9914080c31284030414d829a3b62195c1390bc20dea194c1bf07d50c8e263805c863b1b6c3718ae285ef0bdc78085411dd50bde2a185491f950bae45a808d12590b8e34d84f50eb904de51382d480ef0b5454d91ce80d304dc18e807717d601a474e820785d20172034ce6d040e01a47418d1f0a823a5406a82f6840f04dc2ab80691d0601dc20484130b9216cc747413780d23a0c74a8e390a92347c7368219026e2d5c74f877905220aac14a90350092081c6db80d500c61cbc7228e510423093479a420780d23a0c03b85cb08463a3c10385f9062639444098c971d35081e0348e8323e61f8472888131d3504de03b8c0e80d301a409b81b787ba017209bccb91d2a01a403b8147235604dc007800d0a9e235c32d84c5083e17aa09bd1d300d3347c03b80690d5e3a3a034ce9d144e38e4034842d0e661c344708db707d20c8c74a40699d3a289c71c813711c236dc03b823b1ca20934034410380e6009c06a81b7174d01de68f80770c063a7410f8e6c80ef180c74e8d1f020636dc2f890e91c7200ac09b854301a2394410380770b0a1f2c39a842d021608e473d821111c20f8a108c2910c063a7468f90e91c7204dc5f5857900be2f245578b7b04be0b8c57d40778c063a7468f90e91c7204dc30285fd0abe158c7458bc9155e01dc21285c3084604ec14242079d2a126c7418417171a272c2b184230ad63a2a081c1031c72180c74e85f11d2a081c7228565190a289c74142079a3e3a5406a86031d3a040c71c801f0be202fc26c8893144e420c7288e8307c60a4411e8541207e321420c8b93155e39ec3bc851d00120b6438f83808207180c74e8d1f0be2) (ReplayFast.packedGroup 6 0x289c718854f0a0e38ec027820f23fe1c04385830100f1018e03a80331cbe03540138555144e018c7188e63043a2f0c91e85b306a6398471d8aaf0cba101203ac0331cbe17c403186af1cc5018e0198e5f144e38c410e80d507d2103c175800d06ea226a019c0330be2018c05f8e6300ea2ee472340bf8aae021e2d985c680eb021c6d78071006606747358d0f0a8201d43dc8779206a16b422683f2810f43a4031407580c610641c08dae80c700cc2f88c0f006617c4687819d1cd638c40318daf16ae1de43a980751c8e087474f829107322b0c0d582a080eb343c8c180d1048a10cc71d40639a1e0674735821d006617c420c80bf00c63a7c7238e3b17ce021c37a80751cc501e66628e46806701e472380331b5e0e640688001181e00cc6d780791c8e034471d85b5042e1b447354079806636bc1cc84011c6200e4687819d082e39ac1e9821d0ef21df43bd8e9f0f561d543ce85130cce02ec034807900ea0a843148e6302ce31743ab84290996116491b8502870300f41c04401806643a46d743818816398c2ab815a817f01c42a4823b080100ce019819d1cd500ce1f587810e1e150420c80331a1e085c06a84511c76087471880bf1c8e01c461d8519210608f414890411cba0aec72984fd0c1a150427b838088a3150406a84191789085e6878b9d042d111e0068a66887b0a4421641ab8b96059e81a8e5f0846398c8f188130996325c73340bb88e617f43dd407583b2101c15582a102ce03546d78075088e391a03ac0d51b5e103410e83e900d201d42d681ab1cc2238405d8e5f0f5e110c1cd878d0ef2114481a921b1bbe204c71d8e690c3a399a0d5c1ab08561e443c340bb8b5a01d420680690a8e238472f87af07361e3409687790ef6114481a87552436161428991e30ac219b426980ba82cf0764203821d07d201a42a382ab054210340b3842908863cd472380750b5a1a843c68daf044f238472f416783b2101c015821d02ce3984034854705560a84148840d087a36bc3978e470626062c113801b07120a34302891a887b076415582a1087a111e18991f2887b07642be84071c8e238472f87af073625143bc8e3b206a164486f881307ce12847334439806600b401c8cea880f101c09e84b0880f349c4ad8d0682a715e402f8152880b107c2aa86af159610721f6c53f21650dd61eb805c86e70dcc4aa42778b2a178c372914904ca110c13b86bf0cb21e14291437389ea25421b8c4c3028d0dbe25e84bf09722cc21b0c1bb088d0ae648089ab09e2269a061c11d07da030a01ac671006a0ae479b8c1d0e6214743de8c62869f11dc21c432da3b609a2194c7130fc504c609884c881e700d4079429386e212942028f2709462b32079cf370e66424c39587a1057203cc23184f1209d04f61568292815304f409f8375003a082c054805710b90616039818523c2145490942f385e6000217fc617057e1912116c22d11090bce1bf906e85cf00340bf417b803a05ea0c9c245032617a2113c25118bd05ee428826a81c304f402e407f837e01fc0704143828605ec13f82ff12f20bcc4ba417b92e628340a182f904fe2822097c93f08dd037e00f801d0bfa1e142d980df07c6000402f8605166a04bc3c285b301be0f9c1f185cd0aae47c492684c7098631cc21e817b1326402c1158b9b06dd05ee865804706520d9c1b18bd305aa257418a834e825f007c3c285b301be0f8c00085fd1702173459a860507ce155c92680ad0eae31740bd89ff02ee10f40d782e71ec20d8416a812f095504a6094836d0f661ec43d386f70ea212720ffc93d0d8a2c5202dc603046e154c00f801d00b6325485086a50ca6195432b85b30b8202b423881ff08da23845ea822707ce0dca113d1e907be0e7411385a5023a12020ffc15909c9016e00f81ff04be2384000827f0406015c02d8ba308fe451a0ffc6e5046e19fc203852b0aa6173440d88e1108a00040ff82370aa61b9433f84070b9a108c00f852b108a110c40d88e1096e00042bc83e312de08dc372867f080e23842a985cd0a56206c000857907c6007c42290e90846110c5b586eb065a2324298848d05f213d455b4531823a082a246c4bb091a431c735821d1a1d14ae11b867f0a53184c20e434b86962322291c43b000108de47086030dca052411b4479898a0f3a11bc603003e08dc2fe86e5127e11bc00043ad8a9a0c9429d40e7855a039c23c91b085531504154848d0759056e2d992330846056a28bc00d01510b165f482c5053a0014321450d93222d8a280c49509f7312c209847289db05f410543fd87ae0ff226dc54515321fc43bd851d2049127e560849e82cf10ac0b3412d825a29aa26cc1bf206d04b61028a71025a131c0c984f914da1704352412d80ba04b484184d883370f6c1ee819b00011366503899514be076c26c8a6b14de29c466d9130825b04b453182050dd2043426d44d9840a29bc26c8a6310ae26541818a5f06ba136e53884fd1251136653783051329059e5e7805102cd0eae444844f12ad0bae7308e650206398a152c4d90756120c03442a385d6136a150c2a5054601a4150804885470a8c79644db916a29f45468a2315090cfe845833f00d113661d5806908ee3a5a267c10b00561bba25acc03096a133c3398c1122d9133e781823b18223d5a25acf01047630447aa426784ce)) (q (ReplayFast.packedGroup 6 0x60e0c1819b09f22d4a0c1c6e300f206fc00688ed04d60d4c19b8b4b1672056461880b70306022c0fa426b96a6003434d826b085f13ac5a5426b801a0de4879826a866f2d4c3718079037e0034476836b06a62d2c878815918622b5c0c1808b111611fc19b8b65025b0334096435389d62d4a063c40b12ca01e400688ed16221a6c1918b5108aa066c5a984eb169605641a983f71862458c26f8ebb014e2a84321901b018d102e27e8b5286a7003434d835316210f3e03c90bc879b33a467f8d0501e633aa1e0ccf11a9608ec69243ad8e4e42240728d62871f01e40c3434580f20d121b9c8d709fe108c221436f894205fa1acc75305f33f2c79284331b0d07e603983f307e2146c26681f91a85013e03985ad009d06e60dc86e10e2d09d630383ac841f34c411f8cfc83372bf40cd83231659066e17c84c3164e193425b866704ea2b9c00688dd13b22cbc107825f026e0d64224819b0cf90d660dd84fd06e632bc54983031451083e00688dd03762cac49188730fae083a17ccb2f09fa0dcc03c814684eb00341ac844905f22cb446e81b904ea1e943b787a706f2142c208842f037e056413291db230a033459383b317f206ba1acc2f904ea1d3420884b709b20dba17cc379001a0d644ec82f920aa1dcc38a84c7001a237459191450116023c03c8a1286b309dc13742f985f209fc55c42c18886099202bc20300ae1142150c40b11b10a6621583f0852f225422a89a0851327bc27a89fa84eb27641828b2c8463278c1828b3a83fb23bc46583051141076e29285330b66223a0e6c5d70dbe1e5a081c40f0205016603c805883571b9c90f41a784360f4a0d1c3c105110636260869082ff0f341e7852f245d05d6261846882a7181c34490ba82a3069c10d82191a05048e07a80790245050e0e6889882370b041188ba0822b0a8414b82af053103fe3578443040903865629020819301e48a540c78c520a5a061cab10692076c51d407f83fa1f4a03cc14300fe03fc08a811b01c206fc0ba81af1016003400e80c702fa047484a826904ca1b442168359051a030c86780012456481c2aa8f2902a201e46a383d3031a054c0648c1313e5054e43681ab0ee2113c4cc40c382ea05f408e81bf0c36030c074414380fe03fc08a811b01c206fc0ba81af1016003429680e904d21704794800080ff038408a811b0b6a01fa07fc17f01c2045408d811d037e003400e81a304ea464407f814304ca09bc405884d08de06bc00b815302b21dac8c2838f147109d621a817f01c2045408d81bf04ca202c0d7815911d5068e0708115023604740df81a282ff038408a811b023a06fc0bf81a38346202c13a417f82fe038408e9095022a046c0df800d003a10d4132826f101621342378ac103fa017426389af00fa2baa21ac11d001a2f748a3842d004601720bfc48d01ff2f740708115023606fc006801d00ba11348a383870992202c426891b0d6e05fc21a801701fe054c7d4448d84ca046c8c880e1023a425408a81bf001a0074405884d035e068c00b815902fe0ad40a99185071e0e7203cc00d003a01e47978f2683573c0c0d5834688fb14fc24c446f8bca326a152c6cd1c3106c60d89207054911763398f0281e711dc07940a9801a02a21e2c6030a190e2629f83c482331afc08c408588fa02120cac539032903ee07d846e80f7069403d41d39762137a08cc6b702310656293845c8257074c095407b832a01ea1b3c36706c60c5416a428d870a043440c8389051a17f42938c4a85330a641588e2e852f01a402482970541121e308852888f311e48b944818436309c40742338aa61734119871c88e3128c20e446f895a44d48e84467864a48fa21dcdeb035611c46e643d393fa13d44f84377a3e241ba172c6eb07a63caa09bc5cb0c060ddc09b82e50f0a119c34882271e520ec4889843a88cf0b942e585fd0466017221dc01f05560b5c45b844f15210b962e5801f05ca289c09b83770c0a17f42aa88e11e521e1439284672226245c1558a91116e0bac06a8e1e85cb089c02e413786ee172c2aa8b6f026e289c02e82272226007c3018d47113d04de0498555159610742bb86050bfa3ca4819800f20de10ec237825f05ca047c09b8b1a88eb11d40c382b502710dde2e58a270c06155481986eb00ba004c79485f106ee18142fe85cd23e216c414984810826047a240c20113b106a60c381a888e30a646dd43ad8bfe0eb2118c1ab058100e6118803900623842118c2311dd510e621c87991a56009c6e041498dca0522236c56316f1118e00688b887a30f4426083d4889311244164451979215cc222444d801a21621dbc43f076e03d431143ff801a235a136c26d1e6d0ce619c8486857f0afc87d42c580860b121cbc2af0ce62f920b0c4a1031243f41cb91cf079a0aec1ff816086731e043828338870315b41c044198ce6136a205c4571639101600680228803461410243d38a9e1d621c0c3db175d0c5e18b8d2686a70fdc3f34319924242f207fc0ff18690c0617d831507110bae6cd842b1b250a062798280844f0f5c880421781aa106c04a420f8ad214420d5c2af0631059e5c48b7e817f12a4199910480f3197c26f40758c060ba2031c4c5216d00ce0198e64809f40ac5e74033809e36bc0198226809f343c0318e6b0c0603540198e5f0d5e398c20781b70c06) (ReplayFast.packedGroup 6 0x151c0f1872b206a0f5c09e897b047605ac247811111c6355431d8d4a827b342c61085ad085224640798d1a8133345c2478a3e810716d406e842500ee36b42038015000e0154008854703c61cb43aa87310f7a0f5c20f80db0b2203cc19f8099010635c46a186d10566368a041c60b0da20444041803281e70f5c1b740db8b6a107c2aa8bc1198900461eb80dd083e10240348d9b02d6044403981dd1b4a08ec2508d59232205fc0b9801111ed015600a80dd084a01dc6d68007083e10242aa80551aee364c6d0806905d6366c0b58185047635642da86d11b56150c2b185ed0901015600a80dd084a01dc6d68007083e015406d848f1a2d036e2478073067e101c2a381e30e5640d42048d191a2a10ac61083f11a16132c0408c9705aa268a02ac0dd084a01dc6d68407002a151c0f1872b206a001c20f840900aa026403980db1a36346468a84cd0531036e2a381e30e661cac81a87530a8e05ac0888727170a0eb46ce8d8f001208fc11d842b1b02355479a8245049a07e204ccd1701e6365a02ac0dd084a01dc6d68407002a151c0f18733000e107c20484b700aa345c0b588e3170a357c11d8c971aa617e42da87c316b101566d684070a8e078c39590350ea601cc06d813d00aa00cc68c8d09085602645ed8567184200dc12282db1a163cd4686413d9a2a05ac0ee88e3047e08ec6ae8d7b1aa20c4c5ac40db80e6151c20380db1a2a05ac0ee88e3047e08ec6ae8d7b0422354206dcdad080e151c0f1872b206a015468c842b0132308401b80931a15020e5b38d1c80ab01cc6d684070a8e078c39987ad0e1a424c395903502d6201c0ee88e300aa325c26583f10a061aac06d4055880e0b546b083c10856020454b401581ba109403b8dad080e001c20f85551a5e341c69c807302d604442478d33010634dc1ee91ab001e004c00a8a5d1a5a01542b790d90d12066414940559a5e0e3469081cb00aa29940728d25192e17e45ac40839a0e123c20f8d2f1a62102429f8d270ce603dc696856301061f142c340f787ae273a041c5630856254c3e34077800e037420f84090aaa40f462183d700ee349c69b8d2d1a6234bc69c86730a7e158c039842b0b0e1f048189035076a0fc424984cb099a03dc69940778aaa310c1eb903d000e037420f8409006201dc6b58d751ada35bc2b180730856020c3bb872b206240d41da83f10926132c26680f71ae1020e021829102460c5a03bc0070062155462183d7207a010c06e841f081201dc6d58d931b42366c0e28d4901061e4c39a87770522048c24b408381ba107c6cd855518860f5c6d082eb081230846ac8be702e6020c4c940778062151c15781e30e561cc481a87bd00ee36446c6867300e6307428d851d07ea2d9c277863080ef00c4157854703c61cac81a9031072e36646cf807308560fcc1f8851b099613341da8da3092603da003c0dd083e10942aa8cfd1a0a33ac6798cfb0a8e01dc81e8c431a060f5c3398cf90856001c1cb407781ba10946798ceb1a0a107c6d680772322428c1eb818280ef03742128d0519d6151c67982af1b5a078c39887bd0e5640d41e68ce9091e107c67d8cfd0812003c1d3813d1a06297467c842b184233bc0bb866721b217ec2b7843f068201dc54b4177855e151c3ef863519e2147c64b84cb07dd04f62a391ae81bb04f406e8f29026e089c47083b123aa36b40bb841b1a0a33ac67981839a060e5c67c41778836054209ec0dd026e23842aa8cfd082a2dbc6ca40dd876223841138f2901ba475409b818303a205dc0e3813c83a336b40a88dcb1b86373480f83ec82ef238409b80dd03064754794840f0f0a3bec0e38176830736f476a840f0f0a3b4a09ecf011e063bfc76a864b1c6d03768ea80dd03b223840a8813708361baa06ec1c70aaa2dbc4708f2901ba47540c1813681bb071c7948137044e238400691eb0a86087401581f503a204f40198f951f2203746fa908902c6023a09ec21d0afa00ac09e87770e5a1d5428982a50ce60354106806883eb150c0ec87f70eee1cb43aa92150a263e3c3398fdc83a348545cc87c1089631620e3c5552066004c0e38b81216e2b2c23841c7a2021554819801310aa130c85b41bf8a861fa428e86348307060c20a8e291b6a03cc71641839fce3a340798fe482ef3bf477c864b1c6905460a8859282df1a443a4811b0fd505662da86a51989051689d846905a104b609683c4818f07f422780c6825b0c8c006801d0a9a46fc38e82750b3101be2b3806f0cd1031e1188aec80a709bc002c05300f200140e3801d0166031c56c88c7037613ac27c8ad51862066c0ac808b111605bc18881af025a2b4a063c05300b209fc559805300f2007406389f309d60a044f68c31014e027c48540c780a6016400291e904fe09a40638a8700f200148f4827f038e0bd41398cb909663d7a029c0b302ee2f740e386e7111227e413486df04fe24cc1b689690822055402983651272051434c89610ca216842e885d712ae03341fb82bd03a2057c8ba84dc80a717e487883e900a6255a0bbc26909fa058c0598a5711e20234208815521e62db459e40c780421a6a059c0b308162592059cb53018e02cc0648159085d031e5a98079186210ba059c18315e6172c5a986d500f2031c00688ed037606fc1b5808b02ee222c0d780b30a6a173c3da91bb0a21)))) (q (q (q (ReplayFast.packedGroup 6 0xbc775810b1b0d01c601d8f53005e3bac15382951f560c4c7b5404b80c600f47e5802f1dd63e1410d804b0d821ad408f8063807a3f2c0178eeb1f0a086c01d8f5305ee199c0388063127e125430985530be2016c1d280390abe160c3e58735087a078a038c5fd249e3052031c03d1f9600bc7758f85043600ec7a981730b6a00340ea806310f6460c8c085bf05f600e400b873d15a241842a98fc3072e3f32031c03b1ea607540318fcd0aa6104c0ac40639f0a00bc77582af00763d4c1268f250cce00f47e5821b1f4200ec7a9824d1e4a0914017803d05ee40b47e5403d80761fbc7a9403b8076180c2ed85050076180c2ed83231fd100ee7c2802f1dd63f2c10d803d0cce01c47e682af007639f440787310ec602640318f851f9600bc775803b1cfa203c39887bd043600f433382f700e23f34157826d1f8e06247b5848f2371026616c830680c701c401d802f05aa3e147758fcb043600f433382f71f9a0abc73e826d1f8e0404348862100c500ee01e80711f0a00bc7758fcb043600ec7d580991f9600bc7758f8500e23f3401e8691014a20ec39887bd055e199c17b834f1f8d029601d8fab005e13b401c40998d2212dc04c86e5070a246c85c84c11eb1026660a921f079501c601d8fab00e2025e165842c80e300ec7d5855300e20afc7b540719cfa03947c28fcb005e3bac407872d0eaa154c01e866704360bdc03884951896104c7e48485211901c62f88512807b3e140178eeb00763eac038855305fe3dac14a8fcb04360bdc6198fc70c1e03b42848e7d101e1cac399874f0e0620dc13c830b10a6058c1b1847304be00f2038cf85005e3bac7e5821b00971ca41e9403b805e3bac01d8fcd1f0a08e4197804b0c06176c356807114b6436433a800d00463f22038cfcd0d5a180c0608fc922a2295a025c04b1c2200ec7e6802f1dd608e439480710812172c11b86ad14b501c60178eeb1f0a0a9c7e5821b0472077c39887bd0e5640d439f803b0e52012c7088fcd00e2108c7e28c3d23c649147b584cb012d01c62e582371495012e025802f1dd600ec7e688150e661c3401880710b95012e0178eeb00763f3440a872d0eaa3e142f886031f961ca410d851280773e140178eeb054e08e40968fcb05ee086c0ef872b0e5a1cfc3aa803b1c22012c114851b013217c42fe86050b060c943338c56813300bc7758239007638440258f85054e04b47e5821b03be1cac39f82290b4600e4399870d0aa61714038c40909a1012e01d8e11005e3bac11c80711f0a0a9c0968fcb0436077c399870d06160c347b58be91cfa4594204832f074204e40f28876807704b47e58553065e053c0178eeb0472361c01d81130b62184c2f880010a760b342bc8fc2807700bc77582391f0a0a9c096808b00960cbc7e5821b03be361c39990930aa6088412e8fc3013239f401d83e102b6082c178915717d1012e0178eeb1b0e00ac7c28fcb0436077c39687550e661c0c39582f703923f241f3867901b2210441f80f900d60a2c2e9804b037102660178eeb005604b47e5821b05ee0a9c073816d03ae3f1c0848fc901c60f6204bcc971f8d00f616c82db1e4a2e7c7e18c6f1b0d00be0068099005e339473e402f833a3e1404c81e91f9a0ac404b8269048a09bc1bc803d1c2200bc7e587290a7e361c10f83d321660c245bb8fc30ebe2abc1ac403d8132025c82d803d238e00340d08e7d03ce07ac137852706ba23d43948fcd1f963e146c3805d043e192c1e980631f8d02660528d871f0a0264708905b1f96087c082803d00ba07ac8e681e70a4e3f3439482d30c960f4c7e3810100c5026604c80a582ca39f204cc08b1f5604141d080991ea608f40c381388133155c6628097a1d238447c28097025a07a48a690811f96361c0008fab058639f410f822f02d23dac7a9830d047a25dc42f8138812f3e1430185fd0c0a42d47e58729001e361c000821f025e0f4a04ac3e31135020e05286ba80cf3e9c6bb8edb059a3e5202ac4950aa613ea01bc1d9006e002401b802700e6037420486730a8e078c39590350fd2146c28e83f509de05c201bc0270a8e078c39985550066310c1eb80370e0648e201bc02703c61ccc38186f91f1d002600880270a8e078c39887bd001219cc0df400981ba10240398011004e151c0f187330e061cac81a875303920e342aa800908b6005401b8e9307ba46ac301800f0a0e02cc52e8ccf1c8217d474286ed17b6159c3e887cf024e176416d80ef0e96063c26a8248806f0374008802703c61ccc38180150812040c350803707ba46ac0078a5d0fde392a01bc0dd1d12393c06d80f2802b40f41fe9239004e1be47ed40098022009c2a381e30e621ef439587a1206a01cc06e84090aaa005481e8c4307ae00246688feb1fb613342f98919069e182c02883f108be03ac2d4866f163210c2004c7330e061cac013810301aa3f7c03380090be50056008854701ba102400a8e991d22040c3508e871c9a036c12740158022009c2a381e30e621ef430586350cce005474983dd1e1d005606e840900e6004401381e30e661c3420f8425020603543508097012a08fc0b18037002a428c1eb8e88802b03747878e891c9e036c855817317a60e0c229401181ba107c2128409000e01dc2038dad002a0154008854703c61ccc04181111aa608ec04c41119b5a) (ReplayFast.packedGroup 6 0x349a004c03b068a0134006801d008600242aa805d01ba0f5c20f83b70f9a01e427b87a2809b481c01dc06100e600ec16a800900ba007c3c283d7222603743018149084a0134172815100fa03548ac8083089e2a72041cc170f9901f645f84f51175013606e8425112a004402689a31c3e0354073407380c200ec16a8009073201cc1a48063133d01ce039841f1972491a039c03b05aa002409b80d90c060d7c0b74061801a01842e584250aaa3314089803b05aa0024039807d0106070c55140838b961abc2aa811300760b542128cc500c2002427181a917ae0e6403182b880fb2c6c193807d030e0a8c507407380c2172c2128555198a312c357803b05aa002439e819f03de026c1b284e308e901862e584250aaa331448d811310221abc01d82d5001200341d38061065a45840414061917206a4029cbd7068d00ee01d80ed00b900ee030803b0bfa1814029811f223a003c19280d9103601cc0e084130d2e17043c2832f003e007431285550732021c12f910b0405021e2fe843f096e007c04388c91616143c3f9408780c63d62039c7850c0617f426280ab08f1018601d86050bfa0c9400f801d075217043528c5680a700ec16785fd0c0a018201dc555092a312c01d84728013002408a829100a62b0a004c05305222b0c029855507323d74621800d001201ae07f82e280a70a442fe860500a601861928b6a80a73d7408a8291068a007c08d8053083e074c0aa80790229014e08a8f5d026e30fc20d843a808b01140ce8ec88093108444740459d86014c022807300c2481c75e80491d7219cc06b857d09162c4c49f8b151fe207fc87c833c80c3014c02280491c5e123c16a8115150d014e03985db123620440228049001a01ac75e855518963b0c0298e2f05aa045424790a880a7035c761841f084a15540068eb9009219cc039857d00a6120c23b8ec71d8a0f5c3b390b907722392029cec11d86003475c80490ce601cc2be80611d8a3e4c2668053169901ae022804909163ae403986731d860034029820680c3003485c832d031a0d52022c073008a36ec76180d7084a3af42ed891b0aa6331475584231d82034403090350ef22aec6924061902630848f18ec5085210ac26580611d7d0116043806b1c5e022c06b8073084e011423940878aa601cc043406b9d86349406880731d72087c06a806b0e0a1e0455d80f91d790186030805c81af01cc2e540d1981e01ce7618073003e17c42be8eb901a23af420b8d25043e2aec4e5889d0ef619f406a80d70eaa25f412f8513138219dc87689e081a304dc07d840d1b76043c76040739d7204040688dbb08123b0c20f8ec100e63492080c0d11b763b0c30285fd1d723af42a083eb0ef61d54080821f1a4904062f885130b0a19cc2af8049064a206a068c6050bfa10242f88eb9084a016c2118ebd1d8204041cd8779206a3494000802d043e03445c68eab0abe204c40d83331d890406245811f009101ce06a8073043e040c75f81010e0201aa080c0d5004e007c2f8879f0e16116410b850b085213f476383d7161503ee3c28ec1081e3b0a07cc555198a172c75584251d8636ec06a8224808b00fc09f805c807f0c8c07c8e43073200348c88043008a00fc0a38cb9028212dc2628921020a0424085893f05aa0454271806301f6111454388b515122a3453b8a85125a08040d98bf5016e07341fc83e9025103ee07d8100821704240a384950825042636386b9182a15643ea4105a322010c03a8146820308044d240f981f2481c07c804300f20a7426381b70d2103e60a384c7001a00740a090cb01f20604445911881f3051c26284691972432c81c815509c2466c30f826681df003402940ab8e7a282c0558cb881d7132402e40d987520372052c01700c601de00a802b00db06dc51380eb00ba01b4006807701b2008a03bc8e10aaa43ac3c2818d127e052405284dd198a01da036c06d01db131c04e40eb81da03ac03640ed836e0c3c1e981b70d2203ae1ee8fb907ae3ebc2b1838b1afe03ac5138d7f11c238140138f7d07ae3ebc1ee8fb91dc20e5c04e8fba81d73ca42aa8fb90086199c0758ee10fd20a44091900081d7199c7dc908121ca05247dd8f670b8e14fc0e7860d0b46148206cc07910ae059a04ec5550c7e121c239406d8f0a1554021901d058a258c03686130c22107448d406da102053c62b8687214201b426e815900ef0ad4475406d829e46d489d92510f360f0c0c5806c806f04b4713402ba40e005a00ac017240e002600b806301b2010c02e83d719ba339403b88e100f2049408d80e700123b547798f011b8e19cc23e4009a456238408285470056078c3998703006e3e747128fe30012005404e40378a8e00ac0f1872d0eaa03ac01b8fd907123e5a075cc03177e385a073cda11fba3c0c2678ff281cb153c86940e384c20eba06dc043024501c60388f7c81b340f402e40a5828a0d1204ccdf7043e33f201ec03d002d018e031801680e335fc10f8fb880c7289c01e404b9fc23e6c6a082151b3d00f679586eb0a9e180c02e83dd0a0d00ee209805c805f0df43b787e50729005e01e802f0e52154c01d8f530b6a005c3e181f6802f012c7c2803d00763d4c03880990e561d4c00b8245049a0be200bc00d2302099413480170dd20bca017c063007a3f2c0178eeb034e3e1204cc03d1f96)) (q (ReplayFast.packedGroup 6 0x15c008805b1612180c02488c9096e25bc182837d0ede1d6c87486050976022c00081f100be179401981310506230401785f705b9017e51d8b0b00220c74464805f0d661db43a28241089e13ac5828a690bf2088c462405f91a2092c45940578086007c00d8009003a108c8898b0b00b62c2437490e9156217f40ff8caf0692030c22083032261007600d80490086007c000804f084e019437480610b82170c004801f003a178c8c2844500ae0fdc0cb81a500bd01960048265230a006c00f8061845a13f4585404f80f20c62024c6050bfa006c00480430f0a444c2e18c430936180c204801f144e00ec18d881b0092097c51d8ab11a8e0dfc34e804f00ca052458483030692018416b4065988600ec62b82bf149a07fa024c0430c0a17f42e18c43144e00ec18d801b00121e1488983990c06170400f82650092189462b912b0d2e0044043404984ca18142fe8a2700760c6c00d80090f0a444c24d8409003e05240248a3b1562351c126804e8093002413282831569010e004801b073a47c42f18445032e067c8c280d901d2000200dc6050086006c00485e3088a06940cb9185003e00740ed91130092170c1fb805700bf26e43fa861f240644e42bf4049803600242f18043088a032c8c283768087002400d91130086107c00040438086155400040438012006c00f801d03b6173201ecdf71c2e38946e383971c4d006e021805d0036001c0f280dc803717f4302805d096e010c51385550732007c24d8c4300e600f418d889b0036078449081ef12de32bc0e1849e8087180c0248042809b02647124049801200041f186eb210605942ab81eb001e18142fe8049009a1bac874812f059201c44888262809b100c0ff404984be3224123404380ba12dc00483e3000207c400f89cd012a27544b781bb0fc6097c3d887b7131d006e4ea89cd016e006c12f80b503760ca200dc9d510c626fc36b8b068013002400d800723e201741eb800100be0f6c639401b8c0a17f4301805d0012164400080d90b8215546218425083e03cc0c8801f03f6351c039831b103615d421080910642137c3548315156211d2008c0111615002600485e300ba181400d8579193a4964557856b175e129c09d85c3010a06bc09f8c9d0af21814557813b0aae170c02e84a7083a007c00e856b08ce1e1459a9223003e1ea40cd8043015a0d9c1a6808f0485010e557805f0af204ac837401b8bc60024302805d003e007400081fb0aaa310c06c841f0076170492382c10636067c0cb81a50a76012408c838705de0f1c18a8ea31f110026302805d07ae00040038b81077a178c00f801d166a09dc1608179248616cc00484670b9a155c00d829105561184652822b1325006e00385b30b9a155c02e800907ae000455783db0cfa2cd400d84d700860b4413d82d700f20a6a021c5b30b9a155c26b812b05c1006e2d985cd0aae2cd400f83d300360b5c19a8297061d006e03c89ff00ca059c1a84011869628ea004c0df000f18142fe8603000e17042e1801f003a0f8c0048579095e2aba004c001000f007c00e85c10b86001c5688710800f0024008809d0f0a007c51388570732001c03180150076325c00d868a8023017425b8a27013a18142fe80090c0610943c283990b82170c00f82650022010c129824d01120134197800705ca00542c583d3096a00ea026c425071d010e212878500ba1d9c25b8a27003a351c05f80f10c5a032400dc399000e0054100401182aa00262fe87850c0a065440d809d0bf2180c1d384250b82170c00f805d144e0f5c0088009067601ec1e740118f8608d492d801b216e057a004c00905ca2022004c3d70bf200740088009034604cc0ba815c8023289c003c05d00d6180c1eb911311c2001c008815100990046003807d00ba010c2ad8010808701ac30188e1008601741eb91130aaa40cc03e8149000e2d042048d470126019c437804f018e0c0c65787cc80cf0174035807d0aaa010c81986031a8e024c1eb86050bfa0024092831b10360dfc1b3825f00c30e0c644831e800f0174035807d0aaa010c819860302920f5c889800700c213d422788fa80c313d45a2400780ba01ac03e8555008640cc30183d72226102447085f100c2001c0418d470126019c313862b14a2239c54e804f011a0c144af835d15dd019e8ac80d5012e22b2003c151000e27a43138dcd1c3638b42b18bcf0a864862030c05d00d601f430183d7222623840308e1f02a2189c3e488a680c30174035807d0aaa010c819860307ae444c20488e10be2020c6a3809300ce189c04d80a10ce601841d140a19b2210ac6cc409b81aa22c404d804e80cf0bac04b80670137086410f80a0812f013c10f8258810701f402e801101aa13d4453407d8aaa0afc04b803a809b278c22788a0808715541d3804300760afc06e805c8093012429d4009801a002407f82b6801300ec006804d001223840db807d0aaa43ac3c2801d008617040a4911305da02ac195809b010502ae3308b40813719cc30285fd02aa20240ca82fd1036045c79790b71e0a11dc0a888c3011a0eaa041c2591012086c10f8d3880fb01340db855500760134470878521d6102403e837506562024027c06102a2053410e8ead21323b4c0278ed080fb155401d804d00120b4466290ab0c060dd40b9899307c901866798d4d0476) (ReplayFast.packedGroup 6 0x32740d5814a800f009c01480130002001c02e84b723b21ed43df8a030be9009e0ff80110026009c84187f70236011414f40278022108c027401380ba0004012801f001a017400085db018a004c3738b77182a487c05e8a0b0b66171c2ab8d470081004e000805700ba0314003801300920034030862921060814020918500be351c2c0924304b100962a983930c85004e22b8024801b003400083ff00ba131c000891b16d600c401385db001a004c02e8043006e00e408380690fb601d46394031804e000448d800d00262dac02c8079006e1ebc01883030069009e0008463001b009c05c90830096152c2aa8017001a1bac01d91150022102474f8f031c6e018c780849109b500ee841804b0a961bac0068555002e009c29380b916c20044204801f16ee1fac74f8062801b012c013803b0172420c3fb85270d860c4c5b0854b004e00ec05c908300ba1bac3fb80f5096e00040a58289051a2ddc10583d3001a018c8b682af050d012e013803b0172420c02e80010b8e00442d9804b0fee036c022820b084d012e01d80010b8e16cc0898052808b036c0be84268077011402e80010076131c202403ba106011414f803a808b02e4013c42d004e420c08d803b80ba12dc000800700520d845424027885a017425b80010076420c08d80c1004d00ee01d842d00ba12dc00090830fda046c013c6eb004e0a2201dc05d00aa00ea013c9a306c2009a01dc03b00ba000400b804b07b6412408d8f2b0b9610242748e9f008a34c4752873b1de5012e01d800107c60ecc025901b001e06f2025c04b0002046c4d18289004e02c436989aa80770e640f680a5007501ae19185dc80cf07cc1ff405580020152032c0010b8e312c90840639e02006e22e8ed4801b003400d4061801a0a8202fc00d06e5016e006832c800b00340024057801a02ba028c8030285013600680fc809300342714043801a163a020c00d0b7900f60068ba2807300342734037801a1a6a01ac00d114500ce4018a6080630034472402f900604d2014c00d1169009e0068894804b003446d40238412198c13e401f801a0004137401d80020812003cb1f09ea02ca001cd470002003402e826f04d200742da817304a2000c040873d076642943578843000e16f45b18023149a2022003c24500ba12dc0008d4705120a440a78007112625d48ec87b30f6a1e9c3df910d0bea260c8ed924b140a1ff40d540078002303c00b82f70872351c00f4003801a00740008269048a017425b8d4705120a443a3801b0006172c6628007081214f42aa8017003f0efc1cf8e9f041e1de47808b8f1d490076000805d096e09a46a3828912da1d1c15a801b91260d844bf401585223a7c69882c9058e0aec6d08d19035a3582009c0010017003403540078062009c698400380ba002c333801319fa001c6e38df7002a389c1578002802b37dc3338cfd000e371c0018291054e0a547028ded002a0ab46d940158cfe1a1480780f50c9201fc18085ef07a1000e0038dc70432000c2a48399007218bc0f18dd50e620dec55740138016199c03a8e17000e371c712801b0006001c6e38549073200e48598cfc8017002c00a859f000e004c6e34015800e371c1ed80138ec20f4c05d8c028017002c03a800307320f8a005c0071b8e167c3b080030732389470b80071b8e152401c8cfd21661be402884cf0e0a489414887810812209431589eb1c4d001e0018399000e002c8118cfc800f001c026400b8016389c00980071bee3894001848b0831004e6fb8291056242546d9400b8006001c7128541210245348e6805d1b660a44009802519fa01344a18e2124160f6424985891c2d001e00380e1000e04b47138003008236cc2b7855104aa437402e81530bee0b7c6f64007806e37540208db31bee154400582d9002a33f40038e170ada0e041ed88790b3900560018df71baa388c19c8cfc8017375467e80031bee01046d980151bda154410983390016388c710801d1c2e15b41ed8160803b12442a283690cd100561588270801737dc0208db30562000c2a28942800f084c0374003802a36cc00e8e23000e389c031801f1b8e3cdc39990930fb212248eb800b00061cc43de872b206a151c70880011bee19d421b86350a3e1abc2788e1d181e0fd200fca271c21001e7088a27025a371c7128543002a36cc003801d1c46018c000800d1bee19e415688010515007600e8015802a3844015806300d900767088db3003a15640008500803b38440038063003a371c67e83910aba0f5c70b8e271c4a14fc60190b2803b389c0318e1103b200747108029207a36cc34987d9172a3cda00ec0631c22007c00e8e24805338940318e11003b007403b8db2803f38447138063207a0f748d58db3001e3cdc52e872b1c2e40c400f8469092600a407287371ba900a6708903d03b20f7471380631b663cdc8d580130fb21cc400f84690946188464b8cfd001e297470b80510ec6153c2a386670d1237dc5f683070612033c16c8379051e3d840c9817a803f076481e803a803b389c2478063000e15f40ec803d1c4e018c01a8e2301ee384200dc21b1bed004600085ca801300042ab8cd2800f00a467e40018022000400385fd0c06002411983e48023180c000800700120f9406e83e2800301740248001003a02a400f80430036002400e84232226))) (q (q (ReplayFast.packedGroup 4 0xf9a002c00308ca007400f8003000a13248f48154800b03ac00f800103620012004c0a70241000e00082050022008400880090052000410290f30bb6003c2a5855700060f7a007c0011236044c01385c68007000c00082e900220024014820521e6052c1ae83e321be351c40440098002052c00183570706176c48d820500223fa402e8055099224fc5bb803f0f362ff4004818b07ee06d403386eb002900262ab90570011000e000814b0006009402e40038002176c0a58205002243cc0148003001e0f7c5ee8504801f17e40148001040a43cc2ed80750002081421383e306620a141ea9077001e0064173803c8007000421185b308f6171c1f1855721be000a014c00112361abc2aa811317f9009e2d98bfc802b0a44008840900020ffc00b80151d3e00b47798f0100c611b2012cbdd09910086879800c803b015402e40138026001c02e800d0002172c20083d712360074202814b040a0e0c066844300a20fec21180470ed1007602e8007001a00042e5840107ae004c1dd891b040a43cc23287a901dd004e003805d098e0174003800101a6101400685cb08020f5c0718079084e0fdc0aa400780ba0004012800100ba031400385db001a420c00e9185175e004c6a388790296111c010881919c5004e000800700ba0314006801d230a) (ReplayFast.packedGroup 3 0x155c0048013088a0f24235802280270014148800309260044204800107fe164400b86eb1d3e13a46988f011de6006c351400f800a0a440018011081200042e3850700ca16cc1ff8427002e415c053809f0dd613a401785171d3e11fc7808e3705520d0a005c00107321094005802b030e0d7400f400d800233142aa8330800f001400386b904ae043402640078002001412d819f0066458c0a5400580060034000805b000d000e0008003000a312c089800f00ba000420980d2801f000c8418012800b000c2a985570025000e000891b003e001400780550002131c202835d00060552007c00500d600141f2800506ea)) (q (ReplayFast.packedGroup 1 0x14000800706b6055c05185530aae3242003c001040a000c0028007023a0dc2003c011001a001c12982550002176c00280030016003c29e85530a96) (ReplayFast.packedGroup 0 0x100ba130c001400183fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27838 : (runProg 6 (evenMask 217) (s27838,get4 s27838 0) p27838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h36 h46 h48 h68 h76 h84 h86 h88 h92 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u110 := (R u46 Z2348 46)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4024 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z963,(R Z5314 u86 86),Z963,Z963⟩,⟨Z1918,Z6194,Z1918,Z1918⟩,⟨(R u118 Z2896 118),Z6983,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4754,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,(R Z5541 u126 126),Z1267,Z1267⟩,⟨(R u46 Z2147 46),(R Z6482 u92 92),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3105,Z7134,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z452 65),(R Z5059 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,(R Z5758 u36 36),Z1407,Z1407⟩,⟨(R u46 Z2367 46),(R Z6726 u68 68),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3353,(R Z7275 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z719 u110 110),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1631 u24 24),(R Z5994 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2665,(R Z6833 u68 68),Z2665,Z2665⟩,⟨Z3641,(R Z7640 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4202 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5353 u36 36) u86 86),Z1023,Z1023⟩,⟨Z1957,(R Z6246 u92 92),Z1957,Z1957⟩,⟨(R u113 Z2958 113),(R Z7016 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,(R (R Z4777 u84 84) u106 106),Z284,Z284⟩,⟨Z1296,(R Z5569 u106 106),Z1296,Z1296⟩,⟨Z2217,Z6546,Z2217,Z2217⟩,⟨(R u127 Z3163 127),(R Z7176 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,(R Z5083 u86 86),Z502,Z502⟩,⟨Z1492,(R (R Z5788 u36 36) u126 126),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z6748 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7346 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),(R Z5226 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1736 u36 36),Z6040,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2699 u84 84),(R (R Z6868 u68 68) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3697,(R Z7677 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4282 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5377 u36 36) u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2025 u104 104),(R Z6302 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3013 u126 126),(R Z7061 u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4828 u36 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1322,(R (R Z5637 u106 106) u126 126),Z1322,Z1322⟩,⟨Z2276,(R Z6604 u104 104),Z2276,Z2276⟩,⟨(R u127 Z3254 127),Z7219,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R Z5141 u106 106),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1510,Z5835,Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R (R Z6772 u68 68) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,(R Z7429 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z786 79),(R Z5259 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1799,Z6100,Z1799,Z1799⟩,⟨(R u118 Z2782 118),Z6907,(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3793,Z7731,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4510 u126 126),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u88 Z1218 88),Z5438,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2107,Z6428,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z7109 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4877,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1366,(R Z5714 u36 36),Z1366,Z1366⟩,⟨(R Z2344 u110 110),Z6680,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3273 63),(R Z7241 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5172 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5882,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u49 Z2596 49),(R (R Z6811 u68 68) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3582,(R Z7573 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z887,(R (R Z5284 u84 84) u126 126),Z887,Z887⟩,⟨(R (R Z1866 u68 68) u104 104),Z6148,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2837 127),Z6935,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3854,(R Z7798 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4130,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R Z5327 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z6202,Z1924,Z1924⟩,⟨Z2912,Z6987,Z2912,Z2912⟩⟩,⟨⟨Z244,(R Z4761 u106 106),Z244,Z244⟩,⟨Z1283,(R Z5545 u36 36),Z1283,Z1283⟩,⟨Z2152,Z6494,Z2152,Z2152⟩,⟨Z3114,Z7142,Z3114,Z3114⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5063 u36 36) u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1420 u12 12),(R Z5766 u36 36),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6732 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3373,Z7284,Z3373,Z3373⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z5206 u84 84) u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6004 u68 68) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6842 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3649,(R Z7647 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4222 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1048,(R (R Z5362 u86 86) u126 126),Z1048,Z1048⟩,⟨Z1977,Z6256,Z1977,Z1977⟩,⟨Z2978,Z7024,Z2978,Z2978⟩⟩,⟨⟨(R Z294 u86 86),(R Z4785 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1300,(R Z5586 u126 126),Z1300,Z1300⟩,⟨Z2224,Z6558,Z2224,Z2224⟩,⟨(R Z3175 u126 126),Z7185,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5095 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R Z5797 u106 106),Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R Z6753 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,Z7361,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z753 79),(R Z5232 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1759 u106 106),Z6058,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2717 49),(R Z6877 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3722,Z7689,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4314,Z88,Z88⟩,⟨(R Z1153 u24 24),(R (R Z5383 u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 Z2032 48),Z6312,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3017 u106 106) u126 126),Z7071,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4849 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1332,(R Z5662 u126 126),Z1332,Z1332⟩,⟨(R (R Z2289 u106 106) u112 112),Z6620,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z7224,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z5149 u36 36),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1514,(R (R Z5842 u106 106) u126 126),Z1514,Z1514⟩,⟨(R u49 Z2551 49),(R Z6778 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3531,Z7436,Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5267 u84 84) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,Z6108,Z1809,Z1809⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6912,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,⟨Z3799,(R Z7749 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4610,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5465 u36 36),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),Z6446,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,(R Z7113 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z421 1),(R Z4883 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1388 u92 92),Z5723,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u48 (R u46 Z2350 46) 48),(R Z6713 u68 68),(R u48 (R u46 Z2350 46) 48),(R u48 (R u46 Z2350 46) 48)⟩,⟨(R u127 Z3299 127),Z7249,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z688,(R (R Z5177 u106 106) u126 126),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5956 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z6819 u68 68) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,Z7587,Z3613,Z3613⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R Z5291 u84 84) u126 126),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6945,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3864,(R Z7818 u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z974,(R (R Z5333 u86 86) u106 106),Z974,Z974⟩,⟨(R u46 Z1929 46),Z6210,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u113 Z2940 113),(R Z6994 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z263,(R Z4767 u126 126),Z263,Z263⟩,⟨Z1288,Z5551,Z1288,Z1288⟩,⟨Z2156,Z6524,Z2156,Z2156⟩,⟨(R Z3121 u92 92),(R Z7152 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z484,(R Z5071 u84 84),Z484,Z484⟩,⟨Z1471,(R (R Z5771 u36 36) u106 106),Z1471,Z1471⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6737 u68 68),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3392,Z7304,Z3392,Z3392⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5213 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6018 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,(R Z6853 u68 68),Z2684,Z2684⟩,⟨Z3665,(R Z7654 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4246 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),(R Z5367 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1989,(R Z6268 u104 104),Z1989,Z1989⟩,⟨Z2987,(R Z7041 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4798 u86 86) u126 126),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1304,(R Z5609 u36 36),Z1304,Z1304⟩,⟨Z2238,Z6572,Z2238,Z2238⟩,⟨(R u63 Z3234 63),(R Z7195 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5114 u126 126),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1501,Z5805,Z1501,Z1501⟩,⟨(R u113 Z2533 113),(R (R Z6757 u68 68) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,Z7389,Z3493,Z3493⟩⟩,⟨⟨Z758,(R (R Z5237 u36 36) u84 84),Z758,Z758⟩,⟨(R Z1763 u106 106),Z6068,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6890,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3758,Z7700,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4342 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1159 88),(R (R Z5396 u86 86) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2040,Z6348,Z2040,Z2040⟩,⟨(R u63 Z3037 63),Z7081,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z354,(R Z4860 u36 36),Z354,Z354⟩,⟨(R Z1336 u92 92),(R Z5679 u126 126),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u46 Z2302 46),(R Z6641 u104 104),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u63 Z3265 63),(R Z7229 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5158 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1518,(R Z5850 u106 106),Z1518,Z1518⟩,⟨(R u113 Z2571 113),(R Z6784 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3555,Z7443,Z3555,Z3555⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5274 u36 36) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1814,(R Z6124 u92 92),Z1814,Z1814⟩,⟨Z2806,(R Z6920 u92 92),Z2806,Z2806⟩,⟨Z3828,Z7756,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4654 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R Z5493 u106 106) u126 126),Z1235,Z1235⟩,⟨Z2138,(R Z6454 u92 92),Z2138,Z2138⟩,⟨Z3085,Z7119,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4888 u106 106) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R Z5733 u106 106),Z1393,Z1393⟩,⟨(R u46 Z2358 46),(R Z6718 u68 68),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3319,Z7256,Z3319,Z3319⟩⟩,⟨⟨Z692,(R (R Z5193 u84 84) u86 86),Z692,Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5964 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,Z7611,Z3617,Z3617⟩⟩,⟨⟨Z917,(R (R Z5296 u84 84) u106 106),Z917,Z917⟩,⟨Z1893,Z6172,Z1893,Z1893⟩,⟨Z2859,(R Z6971 u92 92),Z2859,Z2859⟩,⟨Z3875,(R Z7826 u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4188 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,(R Z5341 u86 86),Z984,Z984⟩,⟨Z1937,Z6230,Z1937,Z1937⟩,⟨(R u113 Z2952 113),Z7006,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z272,(R Z4773 u84 84),Z272,Z272⟩,⟨Z1292,Z5561,Z1292,Z1292⟩,⟨Z2204,Z6538,Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z7160,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z491,(R Z5076 u86 86),Z491,Z491⟩,⟨Z1482,(R Z5777 u36 36),Z1482,Z1482⟩,⟨(R u49 Z2512 49),(R (R Z6741 u68 68) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3405,(R (R Z7336 u92 92) u104 104),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z745 79),(R Z5222 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z6032,Z1712,Z1712⟩,⟨(R Z2695 u84 84),(R Z6860 u68 68),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3686,(R Z7662 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4262 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1081,(R (R Z5373 u36 36) u86 86),Z1081,Z1081⟩,⟨(R Z2003 u47 47),Z6284,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2991,Z7052,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z315 15),Z4818,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1308,(R Z5618 u106 106),Z1308,Z1308⟩,⟨(R u48 Z2243 48),Z6590,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3250 127),(R Z7215 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5131 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1505,(R Z5820 u106 106),Z1505,Z1505⟩,⟨(R u113 Z2538 113),(R Z6763 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,Z7422,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z766 15),(R Z5249 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),Z6084,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z6901,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3763,(R Z7715 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4470,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R (R Z5411 u86 86) u126 126),Z1171,Z1171⟩,⟨(R Z2053 u36 36),Z6410,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3051 127),Z7101,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4866 u36 36),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1341,(R (R Z5692 u106 106) u126 126),Z1341,Z1341⟩,⟨Z2340,Z6656,Z2340,Z2340⟩,⟨(R u63 Z3269 63),(R Z7235 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5166,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,(R Z5856 u126 126),Z1529,Z1529⟩,⟨(R u113 Z2575 113),(R Z6792 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,Z7476,Z3572,Z3572⟩⟩,⟨⟨Z864,(R (R Z5278 u84 84) u106 106),Z864,Z864⟩,⟨Z1847,Z6136,Z1847,Z1847⟩,⟨(R u63 Z2815 63),Z6929,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3832,(R Z7769 u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4672 u106 106) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,Z5521,Z1260,Z1260⟩,⟨(R u46 Z2143 46),(R (R Z6468 u92 92) u104 104),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3091,Z7125,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z446 65),(R Z4902 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,(R Z5746 u126 126),Z1399,Z1399⟩,⟨(R u48 (R u46 Z2362 46) 48),(R Z6722 u68 68),(R u48 (R u46 Z2362 46) 48),(R u48 (R u46 Z2362 46) 48)⟩,⟨Z3326,Z7266,Z3326,Z3326⟩⟩,⟨⟨Z708,(R (R Z5197 u84 84) u86 86),Z708,Z708⟩,⟨Z1606,(R (R Z5982 u68 68) u92 92),Z1606,Z1606⟩,⟨(R u113 Z2636 113),(R Z6829 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,Z7631,Z3632,Z3632⟩⟩,⟨⟨Z940,(R (R Z5306 u84 84) u126 126),Z940,Z940⟩,⟨Z1900,Z6184,Z1900,Z1900⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z6977 u92 92),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,⟨Z3885,Z7847,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4046 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5315 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,Z6196,Z1920,Z1920⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6984,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z4757,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1268,(R Z5542 u36 36),Z1268,Z1268⟩,⟨(R u46 Z2148 46),(R Z6484 u92 92),(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨Z3108,Z7136,Z3108,Z3108⟩⟩,⟨⟨Z455,(R Z5060 u84 84),Z455,Z455⟩,⟨Z1409,(R (R Z5761 u36 36) u106 106),Z1409,Z1409⟩,⟨(R u46 Z2373 46),(R Z6728 u68 68),(R u46 Z2373 46),(R u46 Z2373 46)⟩,⟨Z3357,(R Z7277 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5202 u84 84) u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u88 Z1646 88),(R Z5998 u68 68),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2669,(R Z6834 u68 68),Z2669,Z2669⟩,⟨Z3642,(R Z7642 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4206 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z5354 u86 86),Z1025,Z1025⟩,⟨(R u118 Z1960 118),(R Z6248 u92 92),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2961,(R Z7017 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z286,(R Z4781 u84 84),Z286,Z286⟩,⟨Z1297,(R Z5570 u106 106),Z1297,Z1297⟩,⟨Z2218,Z6548,Z2218,Z2218⟩,⟨(R u127 Z3164 127),Z7177,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z5086 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1493,(R Z5789 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z6749 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z7350,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),(R Z5227 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1737,Z6052,Z1737,Z1737⟩,⟨Z2700,(R Z6871 u68 68),Z2700,Z2700⟩,⟨Z3701,(R Z7679 u92 92),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4288 u86 86) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5379 u36 36) u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z2027 u104 104),(R Z6304 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3014 u106 106) u126 126),Z7062,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4831 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1323,(R Z5653 u36 36),Z1323,Z1323⟩,⟨(R u76 Z2277 76),Z6608,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3255 127),(R Z7220 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z5146,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1511,(R Z5836 u126 126),Z1511,Z1511⟩,⟨(R u49 Z2545 49),(R Z6773 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,(R Z7431 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z787 79),(R Z5260 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1800,Z6102,Z1800,Z1800⟩,⟨(R u118 Z2791 118),Z6908,(R u118 Z2791 118),(R u118 Z2791 118)⟩,⟨Z3794,(R Z7734 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4528 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1228 88),(R Z5457 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2108,Z6438,Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z7110 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4878,Z406,Z406⟩,⟨Z1381,(R Z5715 u36 36),Z1381,Z1381⟩,⟨(R Z2345 u110 110),Z6688,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7243,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z671,(R Z5173 u106 106),Z671,Z671⟩,⟨(R (R Z1550 u86 86) u126 126),Z5922,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2597 49),(R Z6812 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3585,(R Z7575 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z888,(R (R Z5285 u84 84) u106 106),Z888,Z888⟩,⟨(R (R Z1867 u68 68) u104 104),Z6150,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6939 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3858,(R Z7800 u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4142,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5328 u86 86),Z969,Z969⟩,⟨Z1925,Z6204,Z1925,Z1925⟩,⟨(R u49 Z2920 49),Z6989,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,Z4763,Z247,Z247⟩,⟨Z1285,(R Z5546 u36 36),Z1285,Z1285⟩,⟨(R u46 Z2153 46),Z6496,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3118,Z7144,Z3118,Z3118⟩⟩,⟨⟨(R Z481 u12 12),(R Z5064 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1447,(R (R Z5767 u36 36) u126 126),Z1447,Z1447⟩,⟨(R u48 (R u46 Z2465 46) 48),(R Z6733 u68 68),(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩,⟨Z3375,Z7286,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5207 u84 84) u86 86) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6006 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),(R Z6847 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3651,(R Z7649 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4226 u84 84) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,(R (R Z5363 u36 36) u86 86),Z1063,Z1063⟩,⟨Z1978,Z6262,Z1978,Z1978⟩,⟨Z2981,Z7028,Z2981,Z2981⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4789 u36 36) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1301,(R Z5598 u36 36),Z1301,Z1301⟩,⟨Z2225,Z6560,Z2225,Z2225⟩,⟨(R u46 Z3189 46),Z7189,(R u46 Z3189 46),(R u46 Z3189 46)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5104,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1497,(R Z5799 u106 106),Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R Z6754 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R Z7363 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5234 u84 84) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1760 u106 106),Z6060,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2718 49),(R Z6882 u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3746,(R Z7690 u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4318,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1154 u24 24),(R Z5388 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2034,Z6328,Z2034,Z2034⟩,⟨Z3018,Z7073,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R Z4852 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1333,(R Z5663 u36 36),Z1333,Z1333⟩,⟨Z2295,Z6628,Z2295,Z2295⟩,⟨(R u127 Z3259 127),Z7226,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R Z5150 u36 36) u106 106),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1515,(R Z5844 u106 106),Z1515,Z1515⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6780 u68 68),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3536,(R Z7437 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5268 u36 36) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1810,Z6112,Z1810,Z1810⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6914,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩,⟨Z3800,(R Z7751 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4622 u106 106),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5466 u36 36) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2134 u106 106),Z6448,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3080,(R Z7115 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z424 1),(R Z4884 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1389 u92 92),(R Z5724 u126 126),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u48 (R u46 Z2351 46) 48),(R Z6714 u68 68),(R u48 (R u46 Z2351 46) 48),(R u48 (R u46 Z2351 46) 48)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7250 u104 104),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u46 Z689 46),(R Z5186 u126 126),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5958 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6820 u68 68) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R Z7590 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5292 u84 84) u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1873,Z6166,Z1873,Z1873⟩,⟨(R u127 Z2849 127),(R Z6959 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3866,(R Z7820 u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4164 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R Z5335 u86 86),Z978,Z978⟩,⟨Z1931,Z6212,Z1931,Z1931⟩,⟨(R u113 Z2943 113),Z6996,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z267,(R (R Z4768 u84 84) u86 86),Z267,Z267⟩,⟨Z1289,(R Z5552 u106 106),Z1289,Z1289⟩,⟨Z2189,Z6532,Z2189,Z2189⟩,⟨(R Z3122 u92 92),(R Z7155 u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z5072 u84 84) u126 126),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1478,(R (R Z5772 u36 36) u106 106),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z6738 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,Z7331,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),(R Z5214 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6020 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2687,(R Z6855 u68 68),Z2687,Z2687⟩,⟨Z3670,(R Z7655 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4250 u84 84) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R Z5368 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1990,Z6270,Z1990,Z1990⟩,⟨Z2988,Z7042,Z2988,Z2988⟩⟩,⟨⟨Z300,(R Z4803 u36 36),Z300,Z300⟩,⟨Z1305,(R (R Z5610 u36 36) u106 106),Z1305,Z1305⟩,⟨Z2240,(R Z6576 u104 104),Z2240,Z2240⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7197,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5120 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1502,(R Z5810 u126 126),Z1502,Z1502⟩,⟨(R u113 Z2534 113),(R Z6758 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z7391,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z760 15),(R Z5242 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z6072,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6894 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3760,Z7702,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4344 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1161 88),(R (R Z5398 u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 Z2044 48),(R Z6402 u92 92),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z3045 127),(R Z7095 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z364,(R (R Z4861 u36 36) u106 106),Z364,Z364⟩,⟨(R Z1337 u92 92),(R Z5680 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u46 Z2303 46),(R Z6642 u104 104),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u63 Z3266 63),(R Z7230 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),Z5160,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1519,(R (R Z5851 u106 106) u126 126),Z1519,Z1519⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6785 u68 68),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3557,(R Z7446 u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5275 u36 36) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1815,Z6128,Z1815,Z1815⟩,⟨(R u63 Z2808 63),Z6921,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3829,Z7758,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4656 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,Z5509,Z1236,Z1236⟩,⟨Z2140,(R Z6456 u92 92),Z2140,Z2140⟩,⟨Z3086,Z7120,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),Z4896,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,(R Z5735 u106 106),Z1395,Z1395⟩,⟨(R u48 (R u46 Z2359 46) 48),(R (R Z6719 u68 68) u92 92),(R u48 (R u46 Z2359 46) 48),(R u48 (R u46 Z2359 46) 48)⟩,⟨Z3320,(R Z7258 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z702,(R (R Z5194 u84 84) u86 86),Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5966 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6824 u68 68) u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7617 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z922,(R (R (R Z5297 u84 84) u106 106) u126 126),Z922,Z922⟩,⟨Z1894,Z6174,Z1894,Z1894⟩,⟨(R Z2880 u54 54),(R Z6972 u92 92),(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3879,(R Z7831 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4190 u84 84) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,(R (R Z5345 u86 86) u106 106),Z985,Z985⟩,⟨(R u46 Z1939 46),Z6232,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u113 Z2953 113),Z7008,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,(R (R Z4774 u36 36) u84 84),Z275,Z275⟩,⟨Z1293,Z5563,Z1293,Z1293⟩,⟨(R Z2210 u47 47),Z6540,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3138 63),Z7162,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z5077 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1483,(R (R Z5782 u36 36) u126 126),Z1483,Z1483⟩,⟨(R u49 Z2514 49),(R Z6742 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,(R Z7338 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z746 79),(R Z5223 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1733 u36 36),Z6034,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2696 u84 84),(R Z6862 u68 68),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3688,(R (R Z7668 u92 92) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4266 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5374 u36 36) u86 86),Z1082,Z1082⟩,⟨Z2015,Z6290,Z2015,Z2015⟩,⟨Z2995,(R Z7056 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z320 15),(R Z4819 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1319,Z5627,Z1319,Z1319⟩,⟨Z2245,Z6592,Z2245,Z2245⟩,⟨(R u127 Z3251 127),Z7216,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5136,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1507,(R Z5821 u106 106),Z1507,Z1507⟩,⟨(R u113 Z2540 113),(R Z6764 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R Z7423 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5252 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1796,Z6090,Z1796,Z1796⟩,⟨(R u113 Z2743 113),Z6904,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3764,(R Z7717 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4482,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R (R Z5417 u86 86) u126 126),Z1181,Z1181⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨(R u127 Z3056 127),Z7106,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4867 u36 36) u126 126),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1343,(R Z5708 u36 36),Z1343,Z1343⟩,⟨Z2341,Z6664,Z2341,Z2341⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7237 u92 92),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5167,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1532,(R Z5867 u126 126),Z1532,Z1532⟩,⟨(R u113 Z2576 113),(R (R Z6806 u68 68) u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3575,Z7487,Z3575,Z3575⟩⟩,⟨⟨Z875,(R Z5279 u84 84),Z875,Z875⟩,⟨Z1852,Z6140,Z1852,Z1852⟩,⟨(R u63 Z2820 63),Z6931,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3847,(R Z7779 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4708 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1262,(R Z5531 u126 126),Z1262,Z1262⟩,⟨Z2144,(R Z6470 u92 92),Z2144,Z2144⟩,⟨Z3094,Z7127,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R Z4903 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5753 u36 36),Z1401,Z1401⟩,⟨(R u48 (R u46 Z2363 46) 48),(R Z6723 u68 68),(R u48 (R u46 Z2363 46) 48),(R u48 (R u46 Z2363 46) 48)⟩,⟨Z3328,Z7269,Z3328,Z3328⟩⟩,⟨⟨Z711,(R (R (R Z5198 u36 36) u84 84) u86 86),Z711,Z711⟩,⟨(R Z1627 u24 24),(R (R Z5984 u68 68) u92 92),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,(R Z6830 u68 68),Z2645,Z2645⟩,⟨Z3633,(R Z7633 u92 92),Z3633,Z3633⟩⟩,⟨⟨Z941,(R (R Z5311 u84 84) u126 126),Z941,Z941⟩,⟨Z1901,(R Z6186 u92 92),Z1901,Z1901⟩,⟨(R u118 Z2886 118),(R Z6979 u92 92),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4122 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z965 u84 84),(R Z5316 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1922,Z6198,Z1922,Z1922⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6985 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4758 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1280,(R Z5543 u36 36),Z1280,Z1280⟩,⟨(R u46 Z2149 46),(R Z6490 u92 92),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3109,(R Z7138 u104 104),Z3109,Z3109⟩⟩,⟨⟨Z459,(R Z5061 u84 84),Z459,Z459⟩,⟨Z1412,(R Z5763 u36 36),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6730 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3359,Z7280,Z3359,Z3359⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5203 u84 84) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u88 Z1647 88),(R Z6000 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2670 u36 36),(R Z6836 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3644,(R (R Z7645 u92 92) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R Z4210 u84 84),Z35,Z35⟩,⟨Z1038,(R (R Z5356 u86 86) u106 106),Z1038,Z1038⟩,⟨(R u118 Z1969 118),Z6250,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2965,(R Z7019 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z288,(R Z4782 u84 84),Z288,Z288⟩,⟨Z1298,(R (R Z5571 u106 106) u126 126),Z1298,Z1298⟩,⟨Z2219,Z6550,Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R Z7181 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R (R Z5087 u86 86) u126 126),Z512,Z512⟩,⟨Z1494,Z5791,Z1494,Z1494⟩,⟨(R u113 Z2526 113),(R Z6751 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R Z7355 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5228 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1750,(R Z6054 u92 92),Z1750,Z1750⟩,⟨(R u49 Z2712 49),(R Z6873 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3706,(R Z7681 u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4294 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z5380 u36 36) u86 86),Z1129,Z1129⟩,⟨(R Z2028 u104 104),Z6306,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3015 u106 106),Z7067,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4839 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1324,Z5654,Z1324,Z1324⟩,⟨(R u76 Z2278 76),Z6612,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3256 127),Z7221,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z5147 u126 126),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1512,(R Z5837 u126 126),Z1512,Z1512⟩,⟨(R u49 Z2549 49),(R Z6774 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3528,(R Z7433 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5261 u84 84) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1801,Z6104,Z1801,Z1801⟩,⟨(R (R u118 Z2800 118) u126 126),Z6909,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,⟨Z3795,(R Z7741 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4550 u126 126),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5462,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),Z6440,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,(R (R Z7111 u92 92) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),Z4881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R (R Z5716 u36 36) u126 126),Z1382,Z1382⟩,⟨Z2347,Z6706,Z2347,Z2347⟩,⟨(R u127 Z3295 127),Z7245,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u46 Z680 46),(R Z5175 u106 106),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5930,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2598 49),(R Z6817 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R Z7577 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z889,(R Z5287 u84 84),Z889,Z889⟩,⟨(R (R Z1869 u68 68) u104 104),Z6152,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u127 Z2841 127),Z6941,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3860,Z7805,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4146,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(R Z5329 u86 86),Z972,Z972⟩,⟨(R u46 Z1926 46),(R Z6206 u104 104),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u49 Z2921 49),Z6991,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z261,Z4765,Z261,Z261⟩,⟨Z1286,(R Z5548 u36 36),Z1286,Z1286⟩,⟨(R u46 Z2154 46),(R Z6508 u104 104),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3119 u92 92),Z7149,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z5066 u84 84) u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1452,(R (R Z5768 u36 36) u106 106),Z1452,Z1452⟩,⟨(R u48 (R u46 Z2468 46) 48),(R Z6735 u68 68),(R u48 (R u46 Z2468 46) 48),(R u48 (R u46 Z2468 46) 48)⟩,⟨Z3378,Z7291,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),(R Z5209 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6008 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,(R Z6848 u68 68),Z2678,Z2678⟩,⟨Z3661,(R Z7651 u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4234 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,(R Z5364 u86 86),Z1064,Z1064⟩,⟨Z1983,Z6264,Z1983,Z1983⟩,⟨Z2984,Z7035,Z2984,Z2984⟩⟩,⟨⟨(R Z297 u86 86),(R Z4791 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1302,(R Z5601 u106 106),Z1302,Z1302⟩,⟨Z2230,Z6566,Z2230,Z2230⟩,⟨(R u46 Z3196 46),(R Z7190 u92 92),(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5105 u36 36),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,(R Z5800 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z6755 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R Z7380 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z755 79),(R Z5235 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1761,Z6062,Z1761,Z1761⟩,⟨(R u49 Z2719 49),Z6884,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3747,Z7696,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4322,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1156 88),(R (R Z5389 u86 86) u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 Z2038 48),Z6338,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u63 Z3024 63),Z7076,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4858 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1334,(R Z5664 u36 36),Z1334,Z1334⟩,⟨(R u46 Z2300 46),(R Z6632 u104 104),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3261 127),(R Z7227 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,(R Z5154 u36 36),Z618,Z618⟩,⟨Z1516,(R Z5845 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2569 113),(R (R Z6781 u68 68) u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3543,Z7439,Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5269 u36 36) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1812,Z6120,Z1812,Z1812⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6916,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩,⟨Z3823,(R Z7753 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4624 u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5474 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,(R Z6450 u92 92),Z2135,Z2135⟩,⟨Z3082,(R Z7117 u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),(R Z4886 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1390 u92 92),(R Z5725 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 (R u46 Z2352 46) 48),(R Z6715 u68 68),(R u48 (R u46 Z2352 46) 48),(R u48 (R u46 Z2352 46) 48)⟩,⟨Z3317,Z7251,Z3317,Z3317⟩⟩,⟨⟨(R u46 Z690 46),Z5190,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5960 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6821 u68 68) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,Z7596,Z3615,Z3615⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5293 u84 84) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1885,Z6168,Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R Z6964 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3868,(R Z7822 u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4170,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R Z5337 u86 86),Z979,Z979⟩,⟨(R u46 Z1933 46),Z6222,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u113 Z2946 113),Z7000,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z269,(R Z4770 u84 84),Z269,Z269⟩,⟨Z1290,(R Z5558 u126 126),Z1290,Z1290⟩,⟨Z2191,Z6534,Z2191,Z2191⟩,⟨(R Z3123 u92 92),(R Z7157 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u76 Z486 76),(R Z5074 u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1480,(R (R (R Z5773 u36 36) u106 106) u126 126),Z1480,Z1480⟩,⟨(R u49 Z2510 49),(R Z6739 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R Z7332 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5215 u84 84) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6026 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2690,(R (R Z6856 u68 68) u104 104),Z2690,Z2690⟩,⟨Z3680,(R Z7659 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4254 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),(R Z5371 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2001 u47 47),Z6272,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2989,Z7045,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z308 15),(R Z4816 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1306,(R Z5615 u36 36),Z1306,Z1306⟩,⟨Z2241,Z6580,Z2241,Z2241⟩,⟨(R u127 Z3248 127),Z7199,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5127,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R Z5816 u126 126),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z6759 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R Z7411 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z761 15),(R Z5245 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z6076 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6898,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3761,(R Z7705 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4350,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),(R (R Z5400 u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 Z2045 48),(R Z6404 u92 92),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z3049 127),Z7096,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z366,(R Z4863 u36 36),Z366,Z366⟩,⟨(R Z1338 u92 92),(R Z5688 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u46 Z2304 46),(R Z6644 u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7231 u92 92) u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5164 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,(R (R Z5852 u106 106) u126 126),Z1520,Z1520⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6787 u68 68),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3559,(R Z7471 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5276 u36 36) u84 84) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,Z6130,Z1817,Z1817⟩,⟨(R u63 Z2811 63),(R Z6925 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3830,Z7762,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4662 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1247,Z5510,Z1247,Z1247⟩,⟨(R u46 Z2141 46),(R Z6460 u92 92),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3087,(R Z7121 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),(R Z4897 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,(R Z5736 u106 106),Z1396,Z1396⟩,⟨(R u48 (R u46 Z2360 46) 48),(R Z6720 u68 68),(R u48 (R u46 Z2360 46) 48),(R u48 (R u46 Z2360 46) 48)⟩,⟨Z3324,Z7262,Z3324,Z3324⟩⟩,⟨⟨Z703,(R (R Z5195 u84 84) u86 86),Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5970 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6826 u68 68) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,Z7622,Z3619,Z3619⟩⟩,⟨⟨Z934,(R Z5301 u84 84),Z934,Z934⟩,⟨Z1896,Z6176,Z1896,Z1896⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z6973 u92 92),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,⟨Z3880,Z7836,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4194 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R Z5350 u86 86),Z986,Z986⟩,⟨(R u46 Z1942 46),Z6234,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u113 Z2955 113),(R Z7009 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z277,(R Z4775 u84 84),Z277,Z277⟩,⟨Z1294,(R Z5565 u126 126),Z1294,Z1294⟩,⟨(R Z2212 u47 47),(R Z6542 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3140 63),Z7171,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z5078 u36 36) u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1490,(R Z5786 u36 36),Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z6745 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R Z7340 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),(R Z5224 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1734 u36 36),Z6036,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2697 u84 84),(R (R Z6863 u68 68) u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3690,(R (R Z7670 u92 92) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4270 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1084,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1084,Z1084⟩,⟨Z2016,Z6298,Z2016,Z2016⟩,⟨Z3006,Z7057,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z328 79),Z4823,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1320,(R Z5633 u106 106),Z1320,Z1320⟩,⟨(R u48 Z2248 48),Z6598,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3252 127),Z7217,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5137 u126 126),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1508,(R (R Z5822 u106 106) u126 126),Z1508,Z1508⟩,⟨Z2541,(R (R Z6767 u68 68) u92 92),Z2541,Z2541⟩,⟨Z3506,(R Z7424 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5257 u84 84) u126 126),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1797,Z6092,Z1797,Z1797⟩,⟨(R u113 Z2744 113),(R Z6905 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3765,Z7724,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4486 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1216 88),Z5418,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2084,Z6414,Z2084,Z2084⟩,⟨(R u127 Z3057 127),(R Z7107 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4869 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1363,(R Z5709 u36 36),Z1363,Z1363⟩,⟨(R Z2342 u110 110),Z6670,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3271 63),Z7239,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5169,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1538,(R Z5868 u126 126),Z1538,Z1538⟩,⟨(R u113 Z2577 113),(R Z6809 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3578,(R Z7567 u92 92),Z3578,Z3578⟩⟩,⟨⟨Z885,(R Z5280 u84 84),Z885,Z885⟩,⟨Z1858,(R Z6144 u104 104),Z1858,Z1858⟩,⟨(R u63 Z2826 63),Z6933,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3848,(R Z7781 u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4751 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1264,(R Z5532 u36 36),Z1264,Z1264⟩,⟨Z2145,(R Z6472 u92 92),Z2145,Z2145⟩,⟨Z3099,(R Z7130 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5057 u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,(R (R Z5754 u36 36) u106 106),Z1403,Z1403⟩,⟨(R u48 (R u46 Z2364 46) 48),(R (R Z6724 u68 68) u104 104),(R u48 (R u46 Z2364 46) 48),(R u48 (R u46 Z2364 46) 48)⟩,⟨Z3351,Z7271,Z3351,Z3351⟩⟩,⟨⟨Z714,(R (R Z5199 u84 84) u86 86),Z714,Z714⟩,⟨(R Z1628 u24 24),(R Z5990 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,(R Z6831 u68 68),Z2647,Z2647⟩,⟨Z3637,(R (R Z7636 u92 92) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z960,(R (R Z5312 u84 84) u126 126),Z960,Z960⟩,⟨Z1906,(R Z6188 u92 92),Z1906,Z1906⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6981 u92 92),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4126 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z5320 u86 86) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,Z6200,Z1923,Z1923⟩,⟨(R u88 Z2903 88),Z6986,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1282,(R (R Z5544 u36 36) u106 106),Z1282,Z1282⟩,⟨Z2150,(R Z6492 u92 92),Z2150,Z2150⟩,⟨Z3111,Z7139,Z3111,Z3111⟩⟩,⟨⟨Z478,(R Z5062 u84 84),Z478,Z478⟩,⟨(R Z1418 u12 12),(R Z5765 u36 36),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6731 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3372,Z7282,Z3372,Z3372⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5205 u84 84) u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1655 u92 92),(R (R Z6002 u68 68) u104 104),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2671 u36 36),(R (R Z6841 u68 68) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3645,(R Z7646 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4214 u36 36) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5361 u86 86),Z1046,Z1046⟩,⟨(R (R Z1972 u104 104) u110 110),Z6254,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2977,(R Z7021 u104 104),Z2977,Z2977⟩⟩,⟨⟨Z291,(R (R Z4783 u84 84) u126 126),Z291,Z291⟩,⟨Z1299,(R Z5580 u126 126),Z1299,Z1299⟩,⟨Z2223,Z6552,Z2223,Z2223⟩,⟨(R u127 Z3166 127),Z7183,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z524 15),Z5089,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1495,(R Z5796 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R (R Z6752 u68 68) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z7356,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z752 79),(R Z5230 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1751,(R Z6056 u92 92),Z1751,Z1751⟩,⟨(R u49 Z2713 49),(R Z6875 u68 68),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3719,(R Z7686 u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4310 u86 86) u126 126),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1142,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1142,Z1142⟩,⟨Z2029,Z6310,Z2029,Z2029⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7070 u92 92),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4842 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1331,Z5661,Z1331,Z1331⟩,⟨(R u76 Z2288 76),Z6618,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3257 127),Z7222,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z5148 u36 36),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1513,(R Z5838 u106 106),Z1513,Z1513⟩,⟨(R u49 Z2550 49),(R Z6776 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3530,Z7435,Z3530,Z3530⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5266 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1808,Z6106,Z1808,Z1808⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z6910 u104 104),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,⟨Z3797,(R Z7748 u104 104),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4596 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5464 u36 36),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),Z6445,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z7112 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4882 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,(R Z5718 u106 106),Z1387,Z1387⟩,⟨(R u48 (R u46 Z2349 46) 48),Z6708,(R u48 (R u46 Z2349 46) 48),(R u48 (R u46 Z2349 46) 48)⟩,⟨(R u127 Z3297 127),Z7247,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u46 Z686 46),(R Z5176 u106 106),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5954 u68 68),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2610 49),(R (R Z6818 u68 68) u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R Z7581 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5289 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6158,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u127 Z2846 127),Z6943,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3861,Z7816,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R (R Z5330 u36 36) u86 86),Z973,Z973⟩,⟨Z1928,(R Z6208 u104 104),Z1928,Z1928⟩,⟨(R u49 Z2932 49),Z6993,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z262,Z4766,Z262,Z262⟩,⟨Z1287,(R (R Z5550 u36 36) u126 126),Z1287,Z1287⟩,⟨(R u46 Z2155 46),Z6512,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R Z3120 u92 92),Z7151,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z483 u12 12),(R Z5068 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1470,(R (R Z5769 u36 36) u106 106),Z1470,Z1470⟩,⟨(R u48 (R u46 Z2469 46) 48),(R (R Z6736 u68 68) u92 92),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,⟨Z3380,Z7296,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5212 u36 36) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6012 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,(R Z6850 u68 68),Z2681,Z2681⟩,⟨Z3663,(R (R Z7653 u92 92) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4242 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),(R (R Z5366 u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1984,(R Z6266 u104 104),Z1984,Z1984⟩,⟨Z2986,Z7040,Z2986,Z2986⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4792 u86 86) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1303,Z5606,Z1303,Z1303⟩,⟨Z2235,Z6568,Z2235,Z2235⟩,⟨(R Z3199 u54 54),Z7191,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5107,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1500,(R (R Z5801 u106 106) u126 126),Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z6756 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,Z7387,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z757 79),(R Z5236 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1762 u106 106),Z6064,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6889 u92 92),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3756,(R Z7698 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4326,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1158 88),(R (R Z5390 u86 86) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 Z2039 48),Z6340,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u63 Z3025 63),Z7079,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,(R Z4859 u36 36),Z353,Z353⟩,⟨(R Z1335 u92 92),(R (R Z5671 u36 36) u126 126),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u46 Z2301 46),(R Z6636 u104 104),(R u46 Z2301 46),(R u46 Z2301 46)⟩,⟨(R u127 Z3263 127),(R Z7228 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5156 u36 36) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1517,(R (R Z5846 u106 106) u126 126),Z1517,Z1517⟩,⟨(R u113 Z2570 113),(R Z6782 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,Z7441,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1813,(R Z6122 u92 92),Z1813,Z1813⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6917,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩,⟨Z3826,Z7754,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z194,(R Z4646 u126 126),Z194,Z194⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5492 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u46 Z2137 46),(R Z6452 u92 92),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3084,Z7118,Z3084,Z3084⟩⟩,⟨⟨Z429,(R Z4887 u106 106),Z429,Z429⟩,⟨(R Z1392 u92 92),(R Z5731 u126 126),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u46 Z2354 46),(R Z6716 u68 68),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3318,Z7254,Z3318,Z3318⟩⟩,⟨⟨(R u46 Z691 46),(R Z5192 u126 126),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5962 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R (R (R Z6822 u68 68) u92 92) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,Z7604,Z3616,Z3616⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5295 u84 84) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1892,Z6170,Z1892,Z1892⟩,⟨(R u127 Z2852 127),Z6970,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3873,(R Z7824 u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4186 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R (R Z5339 u86 86) u126 126),Z980,Z980⟩,⟨(R u46 Z1935 46),Z6224,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u113 Z2947 113),(R Z7002 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z270,(R Z4771 u84 84),Z270,Z270⟩,⟨Z1291,(R Z5559 u106 106),Z1291,Z1291⟩,⟨Z2203,Z6536,Z2203,Z2203⟩,⟨Z3124,Z7158,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z488 76),(R Z5075 u86 86),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1481,(R Z5774 u36 36),Z1481,Z1481⟩,⟨(R u49 Z2511 49),(R Z6740 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R Z7333 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5221 u84 84) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6028 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2694,(R Z6857 u68 68),Z2694,Z2694⟩,⟨Z3684,(R (R Z7660 u92 92) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4259 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R (R Z5372 u86 86) u126 126),Z1075,Z1075⟩,⟨(R Z2002 u47 47),Z6282,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2990,(R Z7046 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z309 15),Z4817,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1307,(R (R Z5616 u36 36) u126 126),Z1307,Z1307⟩,⟨Z2242,Z6584,Z2242,Z2242⟩,⟨(R u127 Z3249 127),Z7201,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5128 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,(R Z5818 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R Z6761 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R Z7416 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5246 u84 84) u126 126),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1788 u36 36),Z6080,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z6900,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3762,Z7709,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4366 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5402 u86 86) u106 106) u126 126),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u48 Z2050 48),Z6406,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3050 127),(R Z7100 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z371,(R Z4865 u36 36),Z371,Z371⟩,⟨(R Z1340 u92 92),(R Z5690 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2338,(R Z6652 u104 104),Z2338,Z2338⟩,⟨(R u63 Z3268 63),(R Z7233 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5165 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1527,Z5855,Z1527,Z1527⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6790 u68 68),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3560,(R Z7473 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5277 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1846,Z6132,Z1846,Z1846⟩,⟨(R u63 Z2814 63),Z6927,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3831,Z7767,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4664 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,(R Z5511 u36 36),Z1259,Z1259⟩,⟨(R u46 Z2142 46),(R Z6464 u92 92),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z3089,Z7122,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z441 65),Z4901,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,(R (R Z5737 u106 106) u126 126),Z1398,Z1398⟩,⟨(R u48 (R u46 Z2361 46) 48),(R Z6721 u68 68),(R u48 (R u46 Z2361 46) 48),(R u48 (R u46 Z2361 46) 48)⟩,⟨Z3325,(R Z7265 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z705,(R (R Z5196 u84 84) u86 86),Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5978 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6828 u68 68) u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,Z7626,Z3620,Z3620⟩⟩,⟨⟨Z935,(R Z5305 u84 84),Z935,Z935⟩,⟨Z1899,Z6182,Z1899,Z1899⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z6975 u92 92) u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,⟨Z3881,Z7841,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4198 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,(R Z5352 u86 86),Z990,Z990⟩,⟨(R u118 Z1956 118),Z6242,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2956 113),Z7015,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z282,(R Z4776 u84 84),Z282,Z282⟩,⟨Z1295,(R Z5567 u106 106),Z1295,Z1295⟩,⟨(R Z2214 u47 47),(R Z6544 u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3162 127),Z7173,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5081 u86 86) u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1491,(R (R Z5787 u36 36) u126 126),Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z6747 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R Z7342 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5225 u36 36) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1735 u36 36),Z6038,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2698 u84 84),(R (R Z6866 u68 68) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3691,(R (R Z7672 u92 92) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4275 u36 36) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1093,(R (R Z5376 u36 36) u86 86),Z1093,Z1093⟩,⟨(R Z2024 u104 104),Z6300,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3012 u106 106) u126 126),Z7058,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4825 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1321,(R Z5636 u106 106),Z1321,Z1321⟩,⟨(R u48 Z2254 48),Z6600,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3253 127),Z7218,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z5138 u36 36),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1509,(R Z5831 u126 126),Z1509,Z1509⟩,⟨(R u49 Z2543 49),(R Z6768 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,(R (R Z7427 u92 92) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5258 u36 36) u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1798,Z6098,Z1798,Z1798⟩,⟨(R u113 Z2745 113),Z6906,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3767,Z7726,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4488 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1217 88),(R Z5424 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2104,Z6420,Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z7108 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4876 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1364,(R (R Z5710 u36 36) u106 106),Z1364,Z1364⟩,⟨(R Z2343 u110 110),Z6672,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7240,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5171 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1547 u86 86),(R Z5872 u126 126),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2594,(R Z6810 u68 68),Z2594,Z2594⟩,⟨Z3581,(R (R Z7571 u92 92) u104 104),Z3581,Z3581⟩⟩,⟨⟨Z886,(R Z5283 u84 84),Z886,Z886⟩,⟨(R Z1865 u104 104),Z6146,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6934 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3849,Z7784,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4752 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1265,Z5533,Z1265,Z1265⟩,⟨Z2146,(R Z6476 u92 92),Z2146,Z2146⟩,⟨Z3100,Z7131,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z450 65),(R Z5058 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1405,(R Z5756 u36 36),Z1405,Z1405⟩,⟨(R u46 Z2365 46),(R Z6725 u68 68),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3352,(R Z7272 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z718,(R (R Z5200 u84 84) u86 86),Z718,Z718⟩,⟨(R Z1630 u24 24),(R Z5992 u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2658,(R (R Z6832 u68 68) u104 104),Z2658,Z2658⟩,⟨Z3639,(R Z7638 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z961,(R Z5313 u86 86),Z961,Z961⟩,⟨Z1911,Z6190,Z1911,Z1911⟩,⟨(R u88 Z2892 88),Z6982,(R u88 Z2892 88),(R u88 Z2892 88)⟩,(R Z4022 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27838 ok27838)
