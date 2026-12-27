import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 9002902918560800620594) (lf 57349)) (node (lf 10805813393) (lf 136352864600088) (lf 10805813393) (lf 10805813393)) (node (lf 118760746303684) (lf 8043744299713359953998) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943823) (lf 6936642379230459625480) (lf 16040943823) (lf 16040943823))) (node (node (lf 1188963496839159812) (lf 100066497314840) (lf 9002983988851651575868) (lf 1188963496839159812)) (node (lf 11142328850567594819598) (lf 8043708243428550230044) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 972854491702034444) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943320) (lf 6789149493632830849036) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731956873) (lf 981890282822516800) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 864786791604420654) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 105014769811498) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 7748380189865518874644) (lf 3195139) (lf 3195139))) (node (node (lf 14698127515) (lf 112163608985616) (lf 14698127515) (lf 14698127515)) (node (lf 105565801365660) (lf 900825491073138746) (lf 105565801365660) (lf 105565801365660)) (node (lf 893029) (lf 909835982755938374) (lf 893029) (lf 893029)) (node (lf 3506485) (lf 9003001981259928535060) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3342697) (lf 7305793459875714990136) (lf 1335431)) (node (lf 56628540203047) (lf 819740897712635932) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 860264503768612872) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 6936777487219280986120) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 95668450738220) (lf 8707836088069808390212) (lf 13624254603)) (node (lf 1974417) (lf 5637570604) (lf 1974417) (lf 1974417)) (node (lf 64327403610181) (lf 882810540257738772) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255135803) (lf 6936777489418304241676) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 131955087138928) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 109963645501492) (lf 66524279136281) (lf 66524279136281)) (node (lf 191321265094684) (lf 97863514972210) (lf 191321265094684) (lf 191321265094684)) (node (lf 3490065) (lf 8707664924895688933396) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 85765396856856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559225) (lf 981896881838440512) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 990902981514461258) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 8707709970787567370278) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 3506553) (lf 8117513249515194957880) (lf 172037)) (node (lf 1400875) (lf 112160655441948) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 945860934235734024) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66528305913909) (lf 8117414143935113560072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887652997286160605188) (lf 95668450787374) (lf 8117540285406610391122) (lf 9887652997286160605188)) (node (lf 133603213598867) (lf 105558753935404) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748167) (lf 1098959680724262932) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443613405) (lf 8117414146134136815628) (lf 16443613405) (lf 16443613405))) (node (node (lf 85771907383428) (lf 1116971880478343184) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924949035) (lf 131954818023476) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832836769) (lf 1098979471933562936) (lf 14832836769) (lf 14832836769)) (node (lf 3440927) (lf 7969840197942238478356) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730837) (lf 112161863352344) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940565910645915652) (lf 117661436018774) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 990910671653404760) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 7969822195638356869162) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 819744752043212816) (lf 7969876248729490063420) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 7896071240443822080028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071970524325265550) (lf 860280996711710732) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130791) (lf 9003074032256896827400) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956875) (lf 136352529055796) (lf 1099008059235991656) (lf 9731956875)) (node (lf 3825639445) (lf 136353133035564) (lf 3825639445) (lf 3825639445)) (node (lf 66526426882073) (lf 1098983323579875366) (lf 66526426882073) (lf 66526426882073)) (node (lf 974959) (lf 9002920912068589207564) (lf 974959) (lf 974959))) (node (node (lf 31337759285257) (lf 918829991159250960) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 1080981565829988404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 891820484734795844) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 9002902902068126203924) (lf 3326251) (lf 3326251))) (node (node (lf 1319055) (lf 1116992771199516696) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 1117012567778066522) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175177963) (lf 1099008059235991647) (lf 16175177963) (lf 16175177963)) (node (lf 3277139) (lf 972870984980430890) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 90119) (lf 3277149) (lf 9003001997752602951730) (lf 90119)) (node (lf 1319057) (lf 119860458373144) (lf 1319057) (lf 1319057)) (node (lf 118760746287240) (lf 1080981565829988436) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040714415) (lf 7969660047360073564168) (lf 16040714415) (lf 16040714415))) (node (node (lf 13490004101) (lf 13691543576) (lf 9003074060844199149628) (lf 13490004101)) (node (lf 16040452263) (lf 8043744272225569259548) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 76972794044428) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955257345633878072) (lf 9002758782482003574796) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10805715081) (lf 113263120769102) (lf 10805715081) (lf 10805715081)) (node (lf 135801968320663) (lf 112161863663662) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 1098983323848310826) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 6567806583544469602324) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 1080973871396290576) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 112162668970042) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 990900782491205702) (lf 16443613413) (lf 16443613413)) (node (lf 3473719) (lf 6936741474914936373286) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3342701) (lf 882806689014251576) (lf 1597579)) (node (lf 1324114369164140550) (lf 112160655376412) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8634058123378647646346) (lf 860278797419986952) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 7305739390291907379208) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 100060054863916) (lf 1062957271447568452) (lf 13624369291)) (node (lf 30240126951443) (lf 837769590141796396) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995510293) (lf 909832138022010900) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056379) (lf 7231952416195958210572) (lf 2056379) (lf 2056379))) (node (node (lf 14161436819) (lf 963883580894396494) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 109964048203828) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810651) (lf 1098976173398679602) (lf 1810651) (lf 1810651)) (node (lf 3375385) (lf 7305739396888977145876) (lf 3375385) (lf 3375385))) (node (node (lf 86322065875085) (lf 112160655245336) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 7896134310629814681664) (lf 565315) (lf 565315)) (node (lf 1108016365720617126) (lf 1062960575552520266) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 8707745999584586399782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 8117540271112959230008) (lf 10000343173)) (node (lf 32438747488267) (lf 1116978477548339228) (lf 32438747488267) (lf 32438747488267)) (node (lf 1062970472097415308) (lf 990896930509520904) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13724918087123332661300) (lf 7748515291257270468616) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 112709673787525) (lf 864786796906020910) (lf 8707854110164899299410) (lf 112709673787525)) (node (lf 1089973376418857106) (lf 1116998268757737516) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311441649815) (lf 860290894061338662) (lf 119311441649815) (lf 119311441649815)) (node (lf 137455329968348) (lf 7748515293456293724172) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10470203524) (lf 900805697044971536) (lf 10470203524) (lf 10470203524)) (node (lf 103916399648939) (lf 117661435084852) (lf 103916399648939) (lf 103916399648939)) (node (lf 1769632) (lf 891816086688284732) (lf 1769632) (lf 1769632)) (node (lf 3178789) (lf 9002857866071852417044) (lf 3178789) (lf 3178789))) (node (node (lf 8117414157133615939732) (lf 105557411659800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907571875973) (lf 113263120121934) (lf 125907571875973) (lf 125907571875973)) (node (lf 16846250187) (lf 1062968266563772504) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 7231970447087142141994) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208351879) (lf 109962102702096) (lf 9002893916859104002108) (lf 11208351879)) (node (lf 33538124898317) (lf 927851484870721564) (lf 33538124898317) (lf 33538124898317)) (node (lf 184725470298128) (lf 860288693293219852) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577880247) (lf 6789068428839538032652) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 864793393975787578) (lf 13892706443) (lf 13892706443)) (node (lf 7852236853) (lf 136347495596076) (lf 7852236853) (lf 7852236853)) (node (lf 1549304248486510616) (lf 860290894329774122) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2056439) (lf 8707809035685718540300) (lf 2056439) (lf 2056439))) (node (node (lf 48932092846089) (lf 112159850135568) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026781) (lf 918836590779252790) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 945863680263340100) (lf 1892515) (lf 1892515)) (node (lf 3522861) (lf 8707773011286746021908) (lf 3522861) (lf 3522861))) (node (node (lf 1564827) (lf 112163071459352) (lf 1564827) (lf 1564827)) (node (lf 118210990497927) (lf 1117005970976735310) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057823949) (lf 6789032397843495747592) (lf 132507057823949) (lf 132507057823949)) (node (lf 3424597) (lf 9003074050948594499626) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 9518817189505810874372) (lf 3514795) (lf 7305757431078695960632) (lf 9518817189505810874372)) (node (lf 1466531) (lf 963883575726948376) (lf 1466531) (lf 1466531)) (node (lf 12175328513094792527882) (lf 9150566962934502342742) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211049) (lf 9002677715489687502856) (lf 7584211049) (lf 7584211049))) (node (node (lf 1812045835) (lf 85766403620892) (lf 8707773037675025088580) (lf 1812045835)) (node (lf 131403384938639) (lf 837765192095219756) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045651) (lf 1098983321835044876) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641107641) (lf 7231889365801174908940) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3422724115) (lf 131954818441328) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 837769590141796404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 846774592856358962) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 8707628896098669903892) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 963882480107700240) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 112163609378880) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1062958376529264710) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 6936804525309719674918) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3178869) (lf 891813888269008952) (lf 1089541)) (node (lf 12282290311) (lf 1080949679992438812) (lf 12282290311) (lf 12282290311)) (node (lf 112713566560397) (lf 860290892048072712) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 8117396129536604045320) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740152582155) (lf 105557613084716) (lf 8707809067571555745862) (lf 24740152582155)) (node (lf 32439284424723) (lf 100061195714604) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762974726248130400632852) (lf 972858889748545556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846250171) (lf 7969822179145682452492) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 1117024659922944112) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526455) (lf 963875879145439284) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 891817741928415288) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 8117396136133673811988) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230797) (lf 3490021400) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 1116998268757901376) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098150) (lf 990907373118521426) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3260741) (lf 9003074048749571244070) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 990893080071340088) (lf 13221666949)) (node (lf 10994736881380318601226) (lf 9150404801462079504412) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 100949364644899552838074382) (lf 1062954524547579912) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 9002920909869565952008) (lf 2023543) (lf 2023543))) (node (node (lf 918813498284261508) (lf 963865988708352046) (lf 9003074072938827055186) (lf 918813498284261508)) (node (lf 64325255864371) (lf 117661166649388) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108004270019068102) (lf 891803992060379174) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 134156258083004) (lf 8707745985290935238668) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 5838921751) (lf 79168327221264) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 113255335444532) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 990896933999181884) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 7969876226739257507860) (lf 3309861) (lf 3309861))) (node (node (lf 270363) (lf 5637570584) (lf 270363) (lf 270363)) (node (lf 8412634141899923931268) (lf 117661166649428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 1062970465587028060) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 8707709972986590625834) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13356032135) (lf 89619862028304) (lf 909830485801779260) (lf 13356032135)) (node (lf 7315365933) (lf 1117002669220626460) (lf 7315365933) (lf 7315365933)) (node (lf 102158438020456222141603906) (lf 882782499154460684) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 7453151215494289850380) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 1116994973108994106) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1117024657037197356) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 891806191083634730) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023615) (lf 9002983962463372509196) (lf 2023615) (lf 2023615))) (node (node (lf 1269787) (lf 1116971880478572560) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 9150449851752004452406) (lf 35738221977645) (lf 35738221977645)) (node (lf 8929278100447367282850) (lf 990899676537126980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 945837292588253204) (lf 3457327) (lf 3457327))) (node (node (lf 855771900466610318) (lf 1080969471201902616) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7896134315035445444742) (lf 136353133035604) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 8117197971152999383048) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 828760194950823986) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 8117414170323392626744) (lf 1335429)) (node (lf 160535408967684) (lf 981902372551442456) (lf 160535408967684) (lf 160535408967684)) (node (lf 129206509478091) (lf 107764958093380) (lf 129206509478091) (lf 129206509478091)) (node (lf 13577380161132323242088) (lf 765686710423339016) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 864780749122306076) (lf 8707809066472044118084) (lf 5033517067)) (node (lf 1974447) (lf 102258474123308) (lf 1974447) (lf 1974447)) (node (lf 64327135158293) (lf 765693306889125908) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905708208312) (lf 765688909446594572) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10134659219) (lf 13691805780) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 100061195714612) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 909832140035276850) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 7231925398996240449556) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569877) (lf 7896134284241535614992) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 1117002671636545600) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 945866985240674378) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 828753597881057318) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 909828286778523704) (lf 4630585349)) (node (lf 1368201) (lf 819740897712701468) (lf 1368201) (lf 1368201)) (node (lf 130306960629957) (lf 891817738707189768) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315699) (lf 7231970428395444469768) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 117658683621420) (lf 972888577166475338) (lf 9887580933094851559428)) (node (lf 11289920813158069854226) (lf 109963645501484) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106488855) (lf 81370840555540) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846332093) (lf 9002839847275296391180) (lf 16846332093) (lf 16846332093))) (node (node (lf 83417800140907063963435012) (lf 819734300642705424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 13691846708) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 105015709335608) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 7231970434992514236436) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638221) (lf 13690568728) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 8855419045659984740416) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1062964968028889170) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 9002812842170206535722) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 734172510832263184) (lf 1098979471933636664) (lf 1543577607)) (node (lf 837765199679471754) (lf 837755298235498524) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130855776895174) (lf 860268902083624972) (lf 130855776895174) (lf 130855776895174)) (node (lf 8121147447) (lf 9002956938666584981512) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 102265520603188) (lf 1098997064119681112) (lf 1171471)) (node (lf 3557187605) (lf 13690896428) (lf 3557187605) (lf 3557187605)) (node (lf 1108003719927611542) (lf 972868785353195558) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056863) (lf 8707754992490189996044) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 112159850070032) (lf 14429642887) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 119852807913524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13060808272824844976194) (lf 1062952873400983612) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3309863) (lf 9002893894868871446548) (lf 3309863) (lf 3309863))) (node (node (lf 778255) (lf 864791188308672536) (lf 778255) (lf 778255)) (node (lf 12027736550504854511682) (lf 981902379933450326) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429734148749317144620) (lf 129749620686943) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342673) (lf 8707755008982864412714) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13745036271621) (lf 1116982327450206224) (lf 8707809062073997606972) (lf 13745036271621)) (node (lf 1433647) (lf 1080976071224852508) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 909804096918732812) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 666609717644263436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214731785) (lf 927847087293972544) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407855638) (lf 112161863401518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 972882534281707562) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034753) (lf 9003074034455920082956) (lf 8658034753) (lf 8658034753))) (node (node (lf 85232590957988797898440714) (lf 837748701165731856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187741) (lf 963882482657837110) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258181) (lf 1062957271447494724) (lf 7047258181) (lf 7047258181)) (node (lf 3227955) (lf 972858890352525332) (lf 3227955) (lf 3227955))) (node (node (lf 4362346525) (lf 13422460952) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125765) (lf 1117012568046501978) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194347) (lf 6124985639985762959368) (lf 16175194347) (lf 16175194347)) (node (lf 3227993) (lf 9002857882564526833714) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 9002920932959310135346) (lf 90117)) (node (lf 12953329821) (lf 113263388508184) (lf 12953329821) (lf 12953329821)) (node (lf 110514207752328) (lf 9150548944137946316878) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943791) (lf 7231790284410349322248) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731907719) (lf 102265520603160) (lf 990895279094595644) (lf 9731907719)) (node (lf 11745452199) (lf 981870486714220572) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970752647314) (lf 990896930777956364) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950812216) (lf 6936723446222775697420) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88520417976457) (lf 1080971125838446656) (lf 88520417976457) (lf 88520417976457)) (node (lf 100617327796375) (lf 112163609231406) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 93465468461098) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 747678908983590932) (lf 3219847) (lf 3219847))) (node (node (lf 12550627475) (lf 109960827142160) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 918839889582620730) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 945864786217418822) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 1062930883168501780) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3178861) (lf 7748515317645549535288) (lf 1597575)) (node (lf 1324087980348203014) (lf 837755296490553372) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8634058124478226456770) (lf 630578720997998600) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679219) (lf 9002812823478508863496) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 10939170860) (lf 9002983993249698086980) (lf 11476787339)) (node (lf 131954281660560) (lf 119852807651372) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972254741) (lf 882786897200971796) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056435) (lf 8707664920497642422284) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 136353133387896) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 112162668757044) (lf 35737953542169) (lf 35737953542169)) (node (lf 1567303803656110108) (lf 1062954527366152242) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3277077) (lf 9002812830075578630164) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 819740897712504856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559201) (lf 1080976073640771648) (lf 12953559201) (lf 12953559201)) (node (lf 16577781959) (lf 990902975072010314) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 7305793449980110340134) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 945857083797553208) (lf 4630683653)) (node (lf 32438747504683) (lf 85767544537116) (lf 32438747504683) (lf 32438747504683)) (node (lf 990904631520952460) (lf 945830694914506760) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13724918087124272185396) (lf 846751503716155400) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 86321394720907) (lf 95662008336430) (lf 972892975212986450) (lf 86321394720907)) (node (lf 837769598262853778) (lf 963875879145439276) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804250415315) (lf 860280998456541222) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443613373) (lf 846753702739410956) (lf 16443613373) (lf 16443613373))) (node (node (lf 10470203538) (lf 702640709660016656) (lf 10470203538) (lf 10470203538)) (node (lf 94905178124558541550665770) (lf 136352864600116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1802456) (lf 882810542942093372) (lf 1802456) (lf 1802456)) (node (lf 3473695) (lf 8117414150532183326740) (lf 3473695) (lf 3473695))) (node (node (lf 121508719730829) (lf 95663149137944) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940565910645915652) (lf 119860459274330) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 118760074444888) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 828755796904312874) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 837759150552727568) (lf 8117450201319434911804) (lf 10134560903)) (node (lf 4094009387) (lf 8855301932278463594524) (lf 4094009387) (lf 4094009387)) (node (lf 7583948817) (lf 765688908842614796) (lf 7583948817) (lf 7583948817)) (node (lf 16712130775) (lf 6124985642184786214924) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956871) (lf 837769597188259894) (lf 9731956871) (lf 9731956871)) (node (lf 7852204085) (lf 113255335444524) (lf 7852204085) (lf 7852204085)) (node (lf 66526426865689) (lf 1098969576328912934) (lf 66526426865689) (lf 66526426865689)) (node (lf 974943) (lf 7969939272735994298380) (lf 974943) (lf 974943))) (node (node (lf 48929945329673) (lf 783705505637187600) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 1117010363385823284) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 909834889686761540) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 7748542319452104507412) (lf 3375405) (lf 3375405))) (node (node (lf 1564833) (lf 112162668757016) (lf 1564833) (lf 1564833)) (node (lf 127007486189767) (lf 1117024662405972080) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507057873101) (lf 5460866824533992112136) (lf 132507057873101) (lf 132507057873101)) (node (lf 3293523) (lf 9002983978956046925866) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155655) (lf 3293533) (lf 1098976173398753330) (lf 155655)) (node (lf 1581217) (lf 131955086458904) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 1080983764853276756) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 8117233999950018412552) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13490069641) (lf 13691805720) (lf 891820485338775620) (lf 13490069641)) (node (lf 16040452239) (lf 9150666010240467468316) (lf 16040452239) (lf 16040452239)) (node (lf 64327403610195) (lf 1062954524816015372) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554777) (lf 6567806579146423091212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 720655664502898824) (lf 13423370324) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010591510958326464662) (lf 963865983540953134) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 1098971775352168490) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 6789167512429386874900) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 1117002668415320080) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 963882482926272570) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 990900776048754758) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 8707628905994274553894) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3285391) (lf 8707746009480191049784) (lf 1335443)) (node (lf 12282355879) (lf 927827290380140572) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 860280996443275272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 7453313342881852227592) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 102265520603180) (lf 1098986069003403332) (lf 13624500363)) (node (lf 63225610018867) (lf 864791188308672556) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327672045589) (lf 909808494965243924) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 7305739392490930634764) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 1117005968225271886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511056563710617616408) (lf 112163071459380) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14832853149) (lf 860290895269298232) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 7453313349478921994260) (lf 3408153) (lf 3408153))) (node (node (lf 103914386186389) (lf 1080949679992307736) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 8043708263219759530048) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 1062960569982378058) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178821) (lf 9002893904764476096550) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 972878681561825336) (lf 13221568645)) (node (lf 58827831894059) (lf 7084369465202851627036) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 990866691188293640) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 9002893888271801679880) (lf 16712114419) (lf 16712114419))) (node (node (lf 112710479126669) (lf 112161864310830) (lf 9003002015344788996178) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 13691846700) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415255) (lf 882810541465698342) (lf 135804250415255) (lf 135804250415255)) (node (lf 137455329968316) (lf 7969876222341210996748) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 1237015) (lf 918820095554453520) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 119860458373172) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 909830485197799484) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 7305793440084505690132) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939724) (lf 13422198808) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311429) (lf 963883583377424462) (lf 125907840311429) (lf 125907840311429)) (node (lf 16846250155) (lf 1098997064119607384) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 7969840210036866383914) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 112161125957648) (lf 891816087292264508) (lf 13355835527)) (node (lf 59927477723179) (lf 109961632448540) (lf 59927477723179) (lf 59927477723179)) (node (lf 22549495824) (lf 860290892316508172) (lf 22549495824) (lf 22549495824)) (node (lf 16577781975) (lf 6936642381429482881036) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 112162669617210) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299797) (lf 1080981565829988396) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248486494232) (lf 882810541734133802) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 2056431) (lf 9002956940865608237068) (lf 2056431) (lf 2056431))) (node (node (lf 84628054144109948558278664) (lf 79170474770448) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 33539064504365) (lf 900825490804703286) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 972885284470063172) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 9002920916466635718676) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 105558753935384) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 117661435084884) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177933) (lf 6936606350433440595976) (lf 16175177933) (lf 16175177933)) (node (lf 3359063) (lf 6936804531906789441586) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 7453331383668640809016) (lf 1106053)) (node (lf 160532187676676) (lf 981897974504865816) (lf 160532187676676) (lf 160532187676676)) (node (lf 12175328519691862294538) (lf 9150666042126304673878) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084186217) (lf 6936723444023752441864) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885787659) (lf 783715955829489692) (lf 7969939303522319876164) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 864786790262095916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 1098955282677751820) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905708437720) (lf 7305676342096147333132) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5570207763) (lf 113263389204558) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 864791188308672564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867820241050) (lf 882810542271004722) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3211529) (lf 9002776801278559600660) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521677) (lf 981896878617214992) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564847) (lf 927851487286640704) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 1062958370959122502) (lf 7449944167) (lf 7449944167)) (node (lf 3440955) (lf 7231952430489609371686) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3277173) (lf 8707755016679445807160) (lf 872488965)) (node (lf 15503646887) (lf 1116978477548273692) (lf 15503646887) (lf 15503646887)) (node (lf 130306960629963) (lf 846751503112175624) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880275) (lf 828737105206640648) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740152582149) (lf 13691543596) (lf 9002983994349209714758) (lf 24740152582149)) (node (lf 63225878470707) (lf 1080963973643681836) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400518164) (lf 990896931314827284) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846119099) (lf 8117396131735627300876) (lf 16846119099) (lf 16846119099))) (node (node (lf 46730922074117) (lf 702640708586242064) (lf 46730922074117) (lf 46730922074117)) (node (lf 136902151184567) (lf 981890277923356724) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810637) (lf 909832140437930040) (lf 1810637) (lf 1810637)) (node (lf 3244315) (lf 828743702276407316) (lf 3244315) (lf 3244315))) (node (node (lf 88521223348365) (lf 100059182366744) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 8043744292016778559552) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098148) (lf 115461539561554) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293509) (lf 6789203553321033809962) (lf 3293509) (lf 3293509)))) (node (node (node (lf 882786900221427845) (lf 3506559) (lf 8707854095871248138296) (lf 882786900221427845)) (node (lf 102816082649227) (lf 7084387479601361141788) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 1062924286098661384) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147507) (lf 8117513223126915891208) (lf 8121147507) (lf 8121147507))) (node (node (lf 918820095555379338) (lf 981880387217866798) (lf 990910672257384536) (lf 918820095555379338)) (node (lf 4094074931) (lf 131954818023468) (lf 4094074931) (lf 4094074931)) (node (lf 972895731106496662) (lf 909832139229970470) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1056891) (lf 9002893890470824935436) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 819734300642869264) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 963883575726948404) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 105015977771068) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 8117450179329202356244) (lf 3326245) (lf 3326245))) (node (node (lf 778273) (lf 117653515960344) (lf 778273) (lf 778273)) (node (lf 1026930679425286276) (lf 119860189937748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722712109) (lf 1098999268176199772) (lf 62129722712109) (lf 62129722712109)) (node (lf 3244369) (lf 9002857878166480322602) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7305658333200028598407) (lf 963859940119330832) (lf 9002920938456868274236) (lf 7305658333200028598407)) (node (lf 7315234829) (lf 927853683893977116) (lf 7315234829) (lf 7315234829)) (node (lf 102157552558725185994768402) (lf 891817738975625228) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 7748299120674179547148) (lf 2039929) (lf 2039929))) (node (node (lf 9346855575561) (lf 109964049014848) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 837765192095268910) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885001) (lf 909832139498405930) (lf 16711885001) (lf 16711885001)) (node (lf 1958079) (lf 9003001976861882023948) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 7084369458605781860368) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 112163609296950) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 107764958167108) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 8707809040083765051412) (lf 3506479) (lf 3506479))) (node (node (lf 1318945) (lf 1116998268757737496) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 981902380201885782) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 630578721601978376) (lf 7584211023) (lf 7584211023)) (node (lf 3539287) (lf 8707691962986127622194) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 846777891995222072) (lf 1597573)) (node (lf 1315106070263595012) (lf 1117024657037197336) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 113813212455051) (lf 12818645087) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194349) (lf 8707628889501600137224) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 112161126055964) (lf 9002956971651933814852) (lf 9597722763)) (node (lf 16174669969) (lf 105557411659820) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076869) (lf 860285395295158292) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905573990584) (lf 8707628891700623392780) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10403094675) (lf 117661435977814) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 963870381587218484) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294557) (lf 945860937054306354) (lf 51133398294557) (lf 51133398294557)) (node (lf 3244301) (lf 7305712375291212873748) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569869) (lf 1080943082922999824) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 927853686309896256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927719) (lf 945866978798223434) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 8707691956389057855526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 8707773031077955321912) (lf 1409392645)) (node (lf 12416508041) (lf 837755296490618908) (lf 12416508041) (lf 12416508041)) (node (lf 121509793800333) (lf 891787499385962504) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 7305757404690416893960) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652990688889487364) (lf 119857706909740) (lf 9002983996548232970314) (lf 9887652990688889487364)) (node (lf 11289920815357093109778) (lf 112162668757036) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 103366625961301253300994070) (lf 1062954525352886292) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846266589) (lf 7231970430594467725324) (lf 16846266589) (lf 16846266589))) (node (node (lf 83418980840614172431630340) (lf 864770297587499024) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 113263120072756) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1062954527768805432) (lf 778331) (lf 778331)) (node (lf 3490077) (lf 7305757411287486660628) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682637) (lf 5637505048) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221260487139394) (lf 9150566950839874437184) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7181262891) (lf 1098993770618060882) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 6936804527508742930474) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 89619861700624) (lf 9003074058645175894072) (lf 2617319431)) (node (lf 1053944579064422562) (lf 900825489059872796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813011087502) (lf 666609717040283660) (lf 113813011087502) (lf 113813011087502)) (node (lf 7986798679) (lf 9003001974662858768392) (lf 7986798679) (lf 7986798679))) (node (node (lf 3154255887) (lf 105564055535668) (lf 9003074076237361938520) (lf 3154255887)) (node (lf 7852171315) (lf 117661435084844) (lf 7852171315) (lf 7852171315)) (node (lf 1777753) (lf 105014501376038) (lf 1777753) (lf 1777753)) (node (lf 1007735) (lf 9002902897670079692812) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 79170474704912) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 131948912214068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 1098983325056270396) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 7748524305053594992660) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614215221262) (lf 109963377033240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 1080981571735781462) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639371844329750572) (lf 134153237332072) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3162451) (lf 9002902914162754109482) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188959098322862084) (lf 10939105304) (lf 9002956967253887303740) (lf 1188959098322862084)) (node (lf 11142112669538808283150) (lf 1117004868243882012) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133605361377491) (lf 945860934504169484) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305946681) (lf 8707529812508821061644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 927848738507571264) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 95663149187118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 972870984376451114) (lf 67626206978123) (lf 67626206978123)) (node (lf 8657969217) (lf 6789149498030877360148) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 918839886764048400) (lf 10537361555) (lf 10537361555)) (node (lf 12953559227) (lf 1117004869988712502) (lf 12953559227) (lf 12953559227)) (node (lf 860261) (lf 1098986074036666436) (lf 860261) (lf 860261)) (node (lf 3277107) (lf 8707836061681529323540) (lf 3277107) (lf 3277107))) (node (node (lf 2214797329) (lf 117661166649368) (lf 2214797329) (lf 2214797329)) (node (lf 110514274869385) (lf 1117024662674407536) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 6272559592575707807752) (lf 16175194343) (lf 16175194343)) (node (lf 3277145) (lf 882803390479368242) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 9002956961756329164850) (lf 155653)) (node (lf 1319069) (lf 13690896408) (lf 1319069) (lf 1319069)) (node (lf 972888033719779464) (lf 9150566958536455831630) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911055) (lf 7453151213295266594824) (lf 16040911055) (lf 16040911055))) (node (node (lf 13490004103) (lf 105564055535640) (lf 1062952873401057340) (lf 13490004103)) (node (lf 11745452175) (lf 1080949679992766492) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 990868890211549196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643491687329514818043960) (lf 7748380185467472363532) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731940489) (lf 13691846819) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 109962840408110) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 1062954526829281322) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 8707610881700160389140) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 963880281084444688) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 864793388674187322) (lf 532543) (lf 532543)) (node (lf 958565) (lf 972886383981690950) (lf 958565) (lf 958565)) (node (lf 3408183) (lf 1098959680724336660) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3195245) (lf 7969876246530466807864) (lf 1204363)) (node (lf 1324114369164197927) (lf 864776894657429532) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8043708269824413548682) (lf 860268901815189512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986896947) (lf 6936804508817045258248) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624270987) (lf 4496719916) (lf 990899677141106756) (lf 13624270987)) (node (lf 1466419) (lf 131948911951916) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 891817739512496148) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056427) (lf 9002812825677532119052) (lf 2056427) (lf 2056427))) (node (node (lf 12013756563) (lf 136353133650040) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 102260219002932) (lf 66524816023605) (lf 66524816023605)) (node (lf 191321265045532) (lf 1062947375842844722) (lf 191321265045532) (lf 191321265045532)) (node (lf 3293461) (lf 6936804515414115024916) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663780156267462668) (lf 864776894657298456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526433) (lf 1117004870659801152) (lf 12953526433) (lf 12953526433)) (node (lf 16577781927) (lf 111063493050442) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 7748515307749944885286) (lf 3506497) (lf 3506497)))) (node (node (node (lf 565253) (lf 3187075) (lf 8707809059874974351416) (lf 565253)) (node (lf 58827026571307) (lf 963856087936040988) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062962225558880396) (lf 972882532000006152) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 112434528969722038816768052) (lf 8707709954294892953608) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 112709673787531) (lf 819750800632234030) (lf 9002984000946279481426) (lf 112709673787531)) (node (lf 1089973376620322978) (lf 981890277923356716) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311441748119) (lf 860285396503117862) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443482301) (lf 8707709956493916209164) (lf 16443482301) (lf 16443482301))) (node (node (lf 10000416900) (lf 702640710196887568) (lf 10000416900) (lf 10000416900)) (node (lf 94905178124558541550665754) (lf 113263388508212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14765719712) (lf 882808887433527356) (lf 14765719712) (lf 14765719712)) (node (lf 3490079) (lf 846758100785922068) (lf 3490079) (lf 3490079))) (node (node (lf 6936696433977169445004) (lf 100059182432280) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907840344261) (lf 131955087179888) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943819) (lf 118754235899992) (lf 16040943819) (lf 16040943819)) (node (lf 3195211) (lf 8707691958588081111082) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 882808888037507132) (lf 11208302727)) (node (lf 3020251149) (lf 9150449837458353291292) (lf 3020251149) (lf 3020251149)) (node (lf 22549495886) (lf 860285394758287372) (lf 22549495886) (lf 22549495886)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 864791194952532022) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864341) (lf 1080977167783411756) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248486510676) (lf 860285396771553322) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 909407) (lf 8117513225325939146764) (lf 909407) (lf 909407))) (node (node (lf 48932092846101) (lf 864770297587728400) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738222026805) (lf 1117012562409111604) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925351) (lf 909834883244310596) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 7969903248337021779988) (lf 3391789) (lf 3391789))) (node (node (lf 1269911) (lf 102260219002904) (lf 1269911) (lf 1269911)) (node (lf 113812943986823) (lf 113263388557390) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726093) (lf 6124949611188743929864) (lf 15906726093) (lf 15906726093)) (node (lf 3342675) (lf 1062942977796407338) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548871) (lf 3342685) (lf 9003074055346641010738) (lf 548871)) (node (lf 1368227) (lf 136353133035544) (lf 1368227) (lf 1368227)) (node (lf 12175328519692063694914) (lf 1117024657037197396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 666607518621007880) (lf 1974385) (lf 1974385))) (node (node (lf 900799099506311300) (lf 113260637044760) (lf 8707755023276515573828) (lf 900799099506311300)) (node (lf 131403384971431) (lf 95661001654316) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369429) (lf 1062926485121916940) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554745) (lf 6789167508031340363788) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1204243) (lf 117661167542358) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1116988373153251374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 860288695843356722) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 6936741465019331723284) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 927853683088670736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 1117004870257147962) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 108864469794886) (lf 16443547845) (lf 16443547845)) (node (lf 3277113) (lf 9002776811174164250662) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3482023) (lf 9002893914660080746552) (lf 1597587)) (node (lf 11745419399) (lf 85767544471580) (lf 11745419399) (lf 11745419399)) (node (lf 121509793849541) (lf 860285394489851912) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846332147) (lf 7748461248061741924360) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 102259078152236) (lf 9003074065242245660740) (lf 7453250302387237781643)) (node (lf 32439150206995) (lf 109963377033260) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327135043605) (lf 945860935041040404) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 7453313345080875483148) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 981902379597906006) (lf 1220629) (lf 1220629)) (node (lf 11511308769138242404404) (lf 927847081589604404) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14832853197) (lf 882810542673657912) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 7748461254658811691028) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230805) (lf 1116978477548142616) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 963875879145603136) (lf 614467) (lf 614467)) (node (lf 1621357445551800420) (lf 1098989372571549770) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195205) (lf 9002956955159259398182) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 8707836081472738623544) (lf 10000375941)) (node (lf 10994736874783114616842) (lf 918834390011133980) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5302214727) (lf 105012488110088) (lf 5302214727) (lf 5302214727)) (node (lf 16712114405) (lf 9002902895471056437256) (lf 16712114405) (lf 16712114405))) (node (node (lf 702640716170477700) (lf 112163273687086) (lf 1062964968028962898) (lf 702640716170477700)) (node (lf 3825639475) (lf 113263120072748) (lf 3825639475) (lf 3825639475)) (node (lf 135804116164807) (lf 882796792805621798) (lf 135804116164807) (lf 135804116164807)) (node (lf 137455329837244) (lf 8117450174931155845132) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 3691192343) (lf 702640712344371216) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 131955086458932) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 945859282216828988) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 7453367392674450538516) (lf 3227941) (lf 3227941))) (node (node (lf 8117414155484147122316) (lf 13690634264) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878649893058) (lf 981897981886939214) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15772246187) (lf 120959097700444) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 8117414162626811232298) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208417415) (lf 112163273441296) (lf 8707755018878469062716) (lf 11208417415)) (node (lf 59926403964941) (lf 981894680399265820) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 846753702135431180) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 112163273785402) (lf 13892968591) (lf 13892968591)) (node (lf 7852171285) (lf 1080983764853276716) (lf 7852171285) (lf 7852171285)) (node (lf 14564384969) (lf 882798991828877354) (lf 14564384969) (lf 14564384969)) (node (lf 2056383) (lf 972854492306014220) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210772) (lf 963849490866274320) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064504349) (lf 918839889314185270) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 972885278027612228) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 7969939277134040809492) (lf 3408175) (lf 3408175))) (node (node (lf 1564823) (lf 963875879145439256) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 119860458373204) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676941) (lf 7231754255613330292744) (lf 15906676941) (lf 15906676941)) (node (lf 3408215) (lf 7231952437086679138354) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 7748479288848530505784) (lf 1138821)) (node (lf 160535408967724) (lf 131948912214040) (lf 160535408967724) (lf 160535408967724)) (node (lf 99740291233317385788735498) (lf 9150666044325327929434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194665) (lf 6789167505832317108232) (lf 7584194665) (lf 7584194665))) (node (node (lf 5033271307) (lf 89620667072540) (lf 8117513256112264724548) (lf 5033271307)) (node (lf 1581231) (lf 109962840096812) (lf 1581231) (lf 1581231)) (node (lf 64327135158341) (lf 860278798225293332) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905708437688) (lf 7969759128750899150860) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3422773267) (lf 113263389466702) (lf 3422773267) (lf 3422773267)) (node (lf 1515577) (lf 109963377033268) (lf 1515577) (lf 1515577)) (node (lf 1126020867820175514) (lf 882803389875388466) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293449) (lf 6789203541226405904404) (lf 3293449) (lf 3293449))) (node (node (lf 33537050976269) (lf 1117004867438575632) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 109964048367680) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 1098987173548294214) (lf 7986815079) (lf 7986815079)) (node (lf 3473723) (lf 7305739406784581795878) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 9002902921859335503928) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 900815593455075356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 882810539452432392) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 13691805740) (lf 1098987168515031110) (lf 24740957921293)) (node (lf 11289668611578937106450) (lf 1116992771199516716) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1761367) (lf 990873288258060308) (lf 1761367) (lf 1761367)) (node (lf 16846332141) (lf 828739304229896204) (lf 16846332141) (lf 16846332141))) (node (node (lf 46732801155093) (lf 79167790186512) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 1080969471201902644) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 972882535221231672) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 8707691946493453205524) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638229) (lf 105557411594264) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663171) (lf 8855401031261475225664) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 115455701016658) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 6936777505910978658346) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3539327) (lf 9003002001051137835064) (lf 1105927)) (node (lf 129205167055019) (lf 900822190524940316) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 1098983321566609416) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 945830695518486536) (lf 8121147495) (lf 8121147495))) (node (node (lf 918820095354028164) (lf 1116988376039227438) (lf 9003002018643323879512) (lf 918820095354028164)) (node (lf 33538661834773) (lf 136352864600108) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108004270019068054) (lf 945860936248999974) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1056887) (lf 8117459182130410602508) (lf 1056887) (lf 1056887))) (node (node (lf 14429642899) (lf 864770297587662864) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 1117005965339246644) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 103361073111100) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 882786897804951572) (lf 3162407) (lf 3162407))) (node (node (lf 221207) (lf 131948911951896) (lf 221207) (lf 221207)) (node (lf 1026932878448541828) (lf 131954818023508) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1639371844329750628) (lf 1098999263142862940) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260753) (lf 8707746001783609655338) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1122313) (lf 981874338628845584) (lf 8117513251714218213436) (lf 1122313)) (node (lf 59927477723149) (lf 112160655704092) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438002440724053245970) (lf 891789698409218060) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926621122665) (lf 7969660049559096819724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1140973577) (lf 112163072270400) (lf 1140973577) (lf 1140973577)) (node (lf 31339772796951) (lf 864786790262145070) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354006221000) (lf 945860936517435434) (lf 136354006221000) (lf 136354006221000)) (node (lf 137455464202430) (lf 1062926485121990668) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 6107144219) (lf 819734302656217104) (lf 6107144219) (lf 6107144219)) (node (lf 35738221912093) (lf 963880283634581558) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 107759119622212) (lf 7315726437) (lf 7315726437)) (node (lf 3522863) (lf 9002956945263654748180) (lf 3522863) (lf 3522863))) (node (node (lf 2214830105) (lf 13691846680) (lf 2214830105) (lf 2214830105)) (node (lf 8486466154191170060422) (lf 1117010369023246422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 8707493781512778776584) (lf 7584210991) (lf 7584210991)) (node (lf 3178841) (lf 9002839868166017318962) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 8707709980683172020280) (lf 1138823)) (node (lf 1368103) (lf 783712100156801052) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 129755190755423) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175186156) (lf 9002776794681489833992) (lf 16175186156) (lf 16175186156))) (node (node (lf 10403029131) (lf 112160655564828) (lf 8117540277710028996676) (lf 10403029131)) (node (lf 1581201) (lf 13422198828) (lf 1581201) (lf 1581201)) (node (lf 64327672078421) (lf 860288693830090772) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056315) (lf 9002776796880513089548) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 119860459233370) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 1116992771199516724) (lf 35737953558553) (lf 35737953558553)) (node (lf 191321265094740) (lf 990896933328093234) (lf 191321265094740) (lf 191321265094740)) (node (lf 3293453) (lf 7748434233061047418900) (lf 3293453) (lf 3293453))) (node (node (lf 85835946946058649289785356) (lf 9150566924451595370512) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 112163071623232) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 972888583004946506) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 7231970444888118886438) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106501) (lf 3424633) (lf 9002920936257845018680) (lf 106501)) (node (lf 1515657) (lf 864776894657495068) (lf 1515657) (lf 1515657)) (node (lf 130305886822541) (lf 909832137216704520) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 7453331357280361742344) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997286160605194) (lf 136350381572140) (lf 1098989367538286666) (lf 9887652997286160605194)) (node (lf 102816619585683) (lf 109964048203820) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 1062930883168428052) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846266557) (lf 7305757406889440149516) (lf 16846266557) (lf 16846266557))) (node (node (lf 83418980840616371454885892) (lf 112159849906192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 13422460980) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 1062950674377728056) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 7453331363877431509012) (lf 3359007) (lf 3359007))) (node (node (lf 103914386137229) (lf 131948911886360) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459212463387459588) (lf 113263389507662) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040960235) (lf 1098993765584724050) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 7231952432688632627242) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 783715955024183312) (lf 7305793462074738245692) (lf 4764803079)) (node (lf 1053937981793255562) (lf 918839887569354780) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130855776895118) (lf 860278797688422412) (lf 130855776895118) (lf 130855776895118)) (node (lf 7986667575) (lf 1062924286098735112) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 13691543604) (lf 1098999263142936668) (lf 5301739535)) (node (lf 64324987412501) (lf 119860458373164) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882133) (lf 1062954526560845862) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007727) (lf 8117477196528920117260) (lf 1007727) (lf 1007727))) (node (node (lf 963870385950048390) (lf 1080943082922672144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029082) (lf 136347495596084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1098981670956818492) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 891794097059708948) (lf 3162411) (lf 3162411))) (node (node (lf 1319067) (lf 112162400288792) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 1117010368754810966) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639370194860933164) (lf 134148204068959) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3195219) (lf 9002920928561263624234) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1188963496369373188) (lf 13086588952) (lf 972880880585080892) (lf 1188963496369373188)) (node (lf 11142328850567594852390) (lf 927827290783072284) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 945832893937762316) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621024313) (lf 9002677717688710758412) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 79724190736521) (lf 105564055699520) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 1116988373152989230) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072629275) (lf 990896932791222314) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162371) (lf 6936723450620822208532) (lf 3162371) (lf 3162371))) (node (node (lf 10537361547) (lf 864770298930003984) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 1080963973643927606) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 1098986069003329604) (lf 7852630117) (lf 7852630117)) (node (lf 3391797) (lf 9002983966861419020308) (lf 3391797) (lf 3391797))) (node (node (lf 4362346521) (lf 119860189937688) (lf 4362346521) (lf 4362346521)) (node (lf 119310502125705) (lf 963883575726997582) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194319) (lf 6567707497755597504520) (lf 16175194319) (lf 16175194319)) (node (lf 3293529) (lf 8707746006181656166450) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 548869) (lf 3244381) (lf 9002983983354093436978) (lf 548869)) (node (lf 12953329809) (lf 117661435084824) (lf 12953329809) (lf 12953329809)) (node (lf 118760746303624) (lf 981902372551442516) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911023) (lf 7748299118475156291592) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731907717) (lf 13423370264) (lf 1098981670956892220) (lf 9731907717)) (node (lf 16040452267) (lf 1116978477548601372) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076883) (lf 105012756545548) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445145505848) (lf 8707610877302113878028) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715085) (lf 13691846851) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418967) (lf 927853685101936686) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 1062942977796333610) (lf 138003542139083) (lf 138003542139083)) (node (lf 3252619) (lf 9002758786880050085908) (lf 3252619) (lf 3252619))) (node (node (lf 12550627467) (lf 981894679593959440) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 112163609329722) (lf 516155) (lf 516155)) (node (lf 827461) (lf 972886377539240006) (lf 827461) (lf 827461)) (node (lf 3424567) (lf 9003074038853966594068) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3244397) (lf 8117450199120411656248) (lf 1335435)) (node (lf 1324114368627269638) (lf 109961632120860) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8634004080183119200394) (lf 666607518017028104) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332403) (lf 7231952413996934955016) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 100066497314860) (lf 9003002007648207601732) (lf 11476885643)) (node (lf 32439284441139) (lf 136347495333932) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 891794096455729172) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056411) (lf 6936804511016068513804) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 113260637093966) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 1116994970222805044) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853197) (lf 1098983324385181746) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 7231952420594004721684) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 109961631989784) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 869299194305118368) (lf 927847081992372288) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 111057654505546) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 882796793409601574) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9002956965054864048184) (lf 9463472261)) (node (lf 58827831877675) (lf 1080949679992504348) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464460) (lf 972852292678778888) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724904574675183108148) (lf 9002857859474782650376) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321394720901) (lf 837765199141748782) (lf 990907373722501202) (lf 86321394720901)) (node (lf 1089971177395601554) (lf 1080969471201902636) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804250415303) (lf 860288695038050342) (lf 135804250415303) (lf 135804250415303)) (node (lf 15906611389) (lf 9002857861673805905932) (lf 15906611389) (lf 15906611389))) (node (node (lf 85771907383428) (lf 7084252365015470014480) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 13690896436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1802400) (lf 891817742196850748) (lf 1802400) (lf 1802400)) (node (lf 3522847) (lf 8707709960891962720276) (lf 3522847) (lf 3522847))) (node (node (lf 8117288054694580748428) (lf 102258474123288) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 112713432342661) (lf 136353133691000) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943787) (lf 1062968272133914712) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 9002839863767970807850) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 878307490117713936) (lf 8707746011679214305340) (lf 13355786375)) (node (lf 7315234859) (lf 112163609083932) (lf 7315234859) (lf 7315234859)) (node (lf 22549217296) (lf 801717705861644300) (lf 22549217296) (lf 22549217296)) (node (lf 16577880279) (lf 6567707499954620760076) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 112163273752630) (lf 11745222795) (lf 11745222795)) (node (lf 4094074901) (lf 131948912214060) (lf 4094074901) (lf 4094074901)) (node (lf 1549287205854937112) (lf 860288695306485802) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 115457138689183988937637950) (lf 945832894541742092) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31338296188937) (lf 109960826880016) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738222026797) (lf 1117024657037197364) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 945863686705791044) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 909808495569223700) (lf 3457325) (lf 3457325))) (node (node (lf 1269903) (lf 109964048203800) (lf 1269903) (lf 1269903)) (node (lf 127008023060679) (lf 981897982155374670) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 6272523563778688778248) (lf 16175177957) (lf 16175177957)) (node (lf 3391829) (lf 1098971775352242218) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 7231970454783723536440) (lf 155659)) (node (lf 1400995) (lf 113255335444504) (lf 1400995) (lf 1400995)) (node (lf 12175256455500754599946) (lf 8855419057754612645974) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211053) (lf 8707529810309797806088) (lf 7584211053) (lf 7584211053))) (node (node (lf 1138699) (lf 89620667007004) (lf 909834883848290372) (lf 1138699)) (node (lf 131403384971407) (lf 819750793317302316) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995625029) (lf 1098955282677489676) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775325369) (lf 6936741460621285212172) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812111379) (lf 119860190535770) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 8043744282121173909550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820241098) (lf 860290894866645042) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3350935) (lf 765693307493105684) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 112159850397712) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 9150566947541339553850) (lf 1564859) (lf 1564859)) (node (lf 134156258156740) (lf 108858631249990) (lf 134156258156740) (lf 134156258156740)) (node (lf 3359035) (lf 9002812839971183280166) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7969885253729721565240) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 963856087935975452) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871749) (lf 860288693024784392) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 7969822176946659196936) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 105564055535660) (lf 9002920943954426413126) (lf 1155085)) (node (lf 63225878454323) (lf 112162400288812) (lf 63225878454323) (lf 63225878454323)) (node (lf 102762089264516544363790356) (lf 972882532805312532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846250203) (lf 7748461250260765179916) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 1117012565295038554) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308765289750364184) (lf 105558753935412) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 121510733389981) (lf 882806688410271800) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490073) (lf 7969822183543728963604) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186381) (lf 95660598984728) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 1080969471202066496) (lf 680003) (lf 680003)) (node (lf 1621361843598311524) (lf 1098989367538212938) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227973) (lf 1098969576328986662) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 9002983986652628320312) (lf 13221601413)) (node (lf 10994736881380184383498) (lf 819740899725983772) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7449731147) (lf 74773770788872) (lf 7449731147) (lf 7449731147)) (node (lf 136355885498596) (lf 909801898499457032) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7526974222789667537028) (lf 95668451049518) (lf 1098993765584797778) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 13422460972) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 891817740720455718) (lf 118211661586583) (lf 118211661586583)) (node (lf 137454792966332) (lf 882782499758440460) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 5838675991) (lf 9150287701274697891856) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 136353133035572) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 972882535489667132) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 7748515297854340235284) (lf 3260709) (lf 3260709))) (node (node (lf 8117414157133615890572) (lf 113254932578328) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 918844288368394372) (lf 1117005970708299854) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9224444023324234301610) (lf 120953259155548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178833) (lf 846770195413827626) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355901063) (lf 927831143100301328) (lf 9002902924058358759484) (lf 13355901063)) (node (lf 4094009357) (lf 1080973872201596956) (lf 4094009357) (lf 4094009357)) (node (lf 50033618231379) (lf 882810539720867852) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 7305577262904345001996) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 981886984287633466) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337364) (lf 1117012562409111596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711885015) (lf 891817740988891178) (lf 16711885015) (lf 16711885015)) (node (lf 2023663) (lf 8707836057283482812428) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107210760) (lf 981863889644191760) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064438813) (lf 864791189650931766) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 990899682979577924) (lf 1990819) (lf 1990819)) (node (lf 3440943) (lf 8117513229723985657876) (lf 3440943) (lf 3440943))) (node (node (lf 1564815) (lf 981890277923356696) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093634) (lf 131955086458964) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080994218402152652) (lf 7748263089678137262088) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3424599) (lf 7969822200036403380274) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 7969840217733447778360) (lf 1204357)) (node (lf 160535408902148) (lf 136347495596056) (lf 160535408902148) (lf 160535408902148)) (node (lf 120410416455883) (lf 105013293342740) (lf 120410416455883) (lf 120410416455883)) (node (lf 8657969257) (lf 6936741458422261956616) (lf 8657969257) (lf 8657969257))) (node (node (lf 2885902347) (lf 837759151358033948) (lf 945863680867319876) (lf 2885902347)) (node (lf 1433745) (lf 100059182432300) (lf 1433745) (lf 1433745)) (node (lf 46734814781461) (lf 860280997248581652) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 8117333081340843999244) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570453523) (lf 13691543636) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 112162400288820) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020317460381850) (lf 891817741525762098) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326217) (lf 6936777493816350752788) (lf 3326217) (lf 3326217))) (node (node (lf 51129237020685) (lf 927820693713305616) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 1080973874617516096) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 1098987168514957382) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 7969822193439333613606) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73733) (lf 3342709) (lf 7969903268128231079992) (lf 73733)) (node (lf 1515687) (lf 918829991964557340) (lf 1515687) (lf 1515687)) (node (lf 130305886871693) (lf 882780300131205128) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315731) (lf 9002839845076273135624) (lf 16846315731) (lf 16846315731))) (node (node (lf 80999653353768227677749252) (lf 10939433004) (lf 9003074066341757288518) (lf 80999653353768227677749252)) (node (lf 11289920815357227335731) (lf 864793387331960876) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 48934106587207) (lf 105013293416468) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846332125) (lf 8707691942095406694412) (lf 16846332125) (lf 16846332125))) (node (node (lf 46732801187861) (lf 79168327057424) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 1116998268757737524) (lf 16711688377) (lf 16711688377)) (node (lf 1810589) (lf 990896933730746424) (lf 1810589) (lf 1810589)) (node (lf 3391773) (lf 9002839851673342902292) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682645) (lf 13422133272) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 9150548936441364922432) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1062964973599031378) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 8707664936990316838954) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 89619861536784) (lf 1062950674377801784) (lf 1006706695)) (node (lf 129204361715851) (lf 918836589034422300) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717199) (lf 1098953083654496264) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147479) (lf 8707809033486695284744) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095555379332) (lf 100066497314868) (lf 1062968266563846232) (lf 918820095555379332)) (node (lf 64325524299827) (lf 113263388508204) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108004270018969750) (lf 945847187588923430) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1056879) (lf 891789699013197836) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 109960826814480) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 117653516222516) (lf 138001260109979) (lf 138001260109979)) (node (lf 942147) (lf 1062954528037240892) (lf 942147) (lf 942147)) (node (lf 3211559) (lf 8707745989688981749780) (lf 3211559) (lf 3211559))) (node (node (lf 778263) (lf 136347495333912) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 136352864600148) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 129755190755432) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293521) (lf 9002893906963499352106) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13745036271623) (lf 1080953530431176720) (lf 945859282820808764) (lf 13745036271623)) (node (lf 11068532865973856059404) (lf 963882480913006620) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020455122562727954) (lf 909832137485139980) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306077785) (lf 8117234002149041668108) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140957193) (lf 112163273834560) (lf 1140957193) (lf 1140957193)) (node (lf 65424633258023) (lf 109962840145966) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 945849386612178986) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 1098955282677825548) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 9150404794865009737744) (lf 6107389979) (lf 6107389979)) (node (lf 33538661785629) (lf 1117002670965456950) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852597349) (lf 1062957277017636932) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 8117540251321749930004) (lf 3162419) (lf 3162419))) (node (node (lf 2214830097) (lf 113263120072728) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1080983771027472474) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 9002641686692668473352) (lf 7449731119) (lf 7449731119)) (node (lf 3211609) (lf 846774593460338738) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 9002857885863061717048) (lf 1204359)) (node (lf 30239724199943) (lf 85765396987932) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410282221707) (lf 134153237332063) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990771) (lf 6789203534629336137736) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 112163273539612) (lf 972885278631592004) (lf 11476770955)) (node (lf 1974465) (lf 13690634284) (lf 1974465) (lf 1974465)) (node (lf 51133264076821) (lf 860290892853379092) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255266875) (lf 6789203536828359393292) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161191059) (lf 131955086876784) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 864793387331960884) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567303803656110108) (lf 105015306682418) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3326221) (lf 801722104512135188) (lf 3326221) (lf 3326221))) (node (node (lf 85837127537679366701088780) (lf 85764859985944) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 963882483328925760) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 972888576562495562) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 846767996390572070) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 7969939296925250109496) (lf 4630618117)) (node (lf 12349390984) (lf 109961632186396) (lf 12349390984) (lf 12349390984)) (node (lf 130306960629901) (lf 909801897895477256) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528306159669) (lf 7969840191345168711688) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9887652997285959254020) (lf 136352529055788) (lf 9003074068540780544074) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 112163071459372) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 1098983322371915796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846135485) (lf 7969840193544191967244) (lf 16846135485) (lf 16846135485))) (node (node (lf 85771907383428) (lf 79170474541072) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 119860189937716) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 1098983324787834936) (lf 778319) (lf 778319)) (node (lf 3408159) (lf 7748479269057321205780) (lf 3408159) (lf 3408159))) (node (node (lf 121506572181645) (lf 136347495268376) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221259480481796) (lf 13691846740) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 990910678095855704) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 7453313361573549899818) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 89619861766160) (lf 7748515319844572790844) (lf 4765048839)) (node (lf 1053944578863022218) (lf 864776895999770652) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130855776862350) (lf 747674510333100044) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712130803) (lf 1098953083654569992) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 131952334995508) (lf 9003074078436385194076) (lf 5301985295)) (node (lf 4094107701) (lf 131955086458924) (lf 4094107701) (lf 4094107701)) (node (lf 48934106603545) (lf 1062940778773078054) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007679) (lf 909804097522712588) (lf 1007679) (lf 1007679))) (node (node (lf 31337759301641) (lf 1116971880478507024) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150619963546) (lf 981902372551442484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 891820491177246788) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 8707754996888236507156) (lf 3244331) (lf 3244331))) (node (node (lf 1319063) (lf 100061195714584) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 1080983770759037018) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639371844329701420) (lf 1099008064269221996) (lf 1639371844329701420) (lf 1639371844329701420)) (node (lf 3227987) (lf 8707809052178392956970) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1188963496839159814) (lf 95668450738200) (lf 8707836083671761879100) (lf 1188963496839159814)) (node (lf 11142328850567594852366) (lf 7896134290838605381660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 972882532268441612) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66527500640313) (lf 6272640659568023879692) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 963875884313002048) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 837765193840148526) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 990885382885965866) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 7231871355800711905300) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 9150449830861283524624) (lf 12550643867) (lf 12550643867)) (node (lf 12953559197) (lf 1116992771199762486) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 909835989198389318) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 990873288862040084) (lf 3424565) (lf 3424565))) (node (node (lf 4362346513) (lf 131954818023448) (lf 4362346513) (lf 4362346513)) (node (lf 119310502109321) (lf 981897974504915022) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194287) (lf 6789068426640514777096) (lf 16175194287) (lf 16175194287)) (node (lf 3342681) (lf 9002893911361545863218) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p36152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c826858b204a0ea407e9177209e15cc8ab87ab0dfe204c1e78eb10142027c81b8fc10b7646621e7c57322ee413c07e858b204a455c3d9870d0ea2463401285630abe0f3c7e08217043209bc16d901722d63fba1e7c7b30e1a1d442c5915920490f0e2e880fd22ee15cc8af858f07860eb42db83cf07f640bc30a85970bb21564411884510250f3e2db915c878740dc8cb80fd01423ac401e80ab1f8216e42e891770b1e457c00e80150ae615842ad8599042e1d2437f88130ab20eac81783fb07e6106c1e740fda2ee413c2b985630ac215743db9187078640942c5804b209a00bc07e8f2f0082466c11c8f970b3246043a4874f0dfe1c244098833232641248b883ad0b6e15628b8d037085a45c28cdc6210c4640fc0948feea32712ac3235171a2e210a207ec7b70ac615848bb904f230e0f0c812804b005e04342c5904d0ae6157408e8fef0c4603f43a486ff0eee0aec19d919b1f8209848c982831f2d464e2ae9177209e1edc8c385630ac20f0c812804b005e04747f7810d0c4615cc2c5904d01fa1d2437f877705760cec8cd8fc104c209e408f903f2326124482488130eaa0ebc2cc8559044e16dc02f9037205e10b41fd83cea33745dc82787b70ac615848c383c3204a012c017811d1fde188c2b9858b209a03f43a486ff023e40fc40983af0b7246662ac8599232f08e47cb40fd9a6a4654758821504e203f480b5195807a09cc10d5193a2e61d3a8c8c615231f16dc2ec51878ac6158417682db1e5e3fbc024811d005d2066023810501a10f0e02283a922ee413c2b983c300923cbc17691550f661c343a88218878701143db9177209e15cc2b18561005e0f0c3d9870d0ea2086417682db1e5e04747f743c3875245541e18f2f092a047c81f40fd820606f489b80fd01991ede3db803d1d6220648c39016a31b162c022902490331edc8bb904f0ae6011417490250b16413440c82710429462e1a781f0a3131ebc89cc839104d1ede3db9181227240928c3c06300c2004c69a9186820706e408180cca30f04140669185837206bc0f8513980c6018400f801322ee413c2b985630abe34d410c82ed05d20b6c79790171fde0b241a4834b1f8207c48ac81b522723ac28c0d177209e15cc2b1855d0b16413410b821904ce09c416d91811f811ede00f805500ce40bc3db90250b1641343a486ff10261d743aa80651f2e165c1d5801322ee413c2b985630abe08a417891851f8216e413385590c463fbc165833b049e024c04c8eb1206e041421880d08f6f1d4438687b30e921bfc3db8597075645dc82785730ac2157c1ef83c1096a1254240903ea30b019c817859700ca3e5c3a486ff0eaa015411382790ac6157412e48198ae61d2c381881900ce40bc8c1c59722fb18542d65177a2ee163481280450ae6085c8be858d204a01142c4904d0ae6158c2ae8d3504e6099c1388eb11f82405c12e825f050a0d247f7821905b23cbc02681bd2271460612f901706923fba8bfc267042d45f62c69025008a0ea42b983bf0b1241348af858d204a01142b9917b8f661c348bcc751042d45de3a8870d0f6616348128045075245d62b983bea2e345c425584992092140c81f51738e1245c64198646a2df15cc10b516d8cde056c187516b86920b228b4c7c30dfe1d2410b5167a07e140c24151658f8621143d551638f5e1c1c41391618c2a17628aec58b209a457c82585730ab6023c1d6861522ba17648878410a2bf099c1398fc1013e3ac28aec029003a112c226915b87e640ba8acc03f04ca161c10b5157875245547978025002a0eec1df84a7007e412475881bf028145562c18043095a0f0a8a9c43b07a9454624c81130279453e2c282ed04354536337815b09a91c8e3a7882b0e45452e02783d0a2931cbc4088840a28f1e0c426883a82931a9c28941438292005c0a15143813e03322efc3b52285176e2ef854d0bb545162db85dca28717340558426a2831ac41ad513f8aa216b289ec09f22770a0c12e5139827e009489b8107019944de08d811903e144d62d79125a24a1d52899c60908b944561d883cea1f701bc017475b842243ea003c00700064452387c70f0eb544c63ac87bf901e1efa886d10d0eb944be42287c2a25b0ec41ea512b8dfe1eda894c001224f16641135125908a205a885c3b12215448e422875ca24300940a3511f8f721f123f0c7090fc1447600380012237165c1ee511988720f5288bc70310311dee384877a8f731c0c3dc51158b6e1042889c3b107a544462ee910f8f86443642288228eaf211c3ab510b8b1a0f52884c11d028d441e37b86828ef321143aa475f8ef220e43af51058b3216ba881c11f028d05660aa8159005d44060ab8153005d43fe0c0851296e3105c22e439d870a0e724f9c0a3050a0982043c11d058d020e0418087005d278605a80fa93b327844f98327063627624f9c9e116e20c644f949e1864a0c5c19189e0a1fb43f4243849b204543f6812848f207d43ee08e8631058d43e60be8181085106de0d681b703e143de253848f208d43d617e8338a1e308342b382bf046943be87890ef05c60b347fc50f185be43c2879c46f123543be87790f185d20b4c7fa50ef9fd60b6c80f50eda036185480e50eb80d201b40f850e3809e438a874c04d028d439e1d484a30779439601b8041007a378a871c43107a9) (ReplayFast.packedGroup 6 0x108a043c211010d0c361c8830c86230e44188431387220c4a23ec3b708f90d861c7836086b70e3c1ad4359871e0d6211ac20d0469097e107825e93e7083c4f942c384220b0a163c211058d12161db848488ff0edc23f43f587660fd2185c39106150c3e1c8830e8597084416542c584220b12164c21105910986107826087ef0ecc1fb43f387660fca1f7c3b307dd0fc61d983f0884f0ed42134429876a10a2241c3b709050e9e1c683a696e317f45b850f9876a43e28ffc3b323fd471e10791c6a2bb08448ae516d872245b2904c05122153eae0e081428e5b20fc396473f8e7e076a3f8c8110fe11e1e41f87869e033c047d55207850a028c12e48358e4a20d2902c5a50d2944662c59118a40717842f38570a40306240a4440580ca01c420242918dea0a440f851ff80e2169c1fb43c187520f028fed1e90c3947ee8fd848b094a12847a751fba3f6126424a8f50a3f73db425690929f4b1a9c29886cc89030edc2404f01a3f63c042568fa4a3f7126424a8efea3f307e41b491f782e606828fac499212947ce2568499212d47c60c480e103e147be0bb86a108de13fa8f6c6a906b547ae12a835a87a7012c1e951e98bf617e42b8483d907e20f25dccbaf176a11bc5dc4df1a3d237c40cc819b1bc537c670581951be147a67008deb032e39028f3c28304b547967ac90a3091a426a8f1cf81214e125c86551e18dd21b22240c63b09013eb633583e709ad3eae7838fad092e3eaa83dcf4920f6125c8344481825212028efd15f23ae15c28eec3b50b9a15c28edc04d2285454e027915286bb0e3c1ae47618f361d821eac42d07a9476608f8482a3af16942d086f4a3ab0edc08f8480a0eb125c83a51d38d520d728e8c3b70901473e03e91cd903e1c564078714a397036c140435f871e0d7a8e4c38f0d520d7a8e3c5cd0156097a8e2c5790b5d180e30386030ae10ef61d483bca387024c12751c19302299c05a8aca963b15e41e049c593b227148e08b1306522c728e0c31d06422cda4e2c9d913ae271418f89c8a37f1ba434c51bd871e18b43188360a377026412747b3901e1eca392c80f0e491c9e3cd87269cb714d42a34e539ca612ac2498e589ca7394c24c8e5aa37304dc0d051b781ca11728dac38d04160e9a8d9c5f50716036c13f51b1875215fc1df51af81260f0a8d6c57d0bb946ae2c085b90126465412691a9a2461d228d3c0d70de9469604c824c8eef21143bb51a3841615228d0c0e50215467e2c2858121594676094848485f30e2417c519b8e0e1eb28ccc039077d464e1d9806b01da0fda8c6c18102fa10928c3c159005e05ec0f851818f3a1dae426876aa2ef078c0f7810a8e6f212439b40d78d4a1a8c2b840d381a6005406b51758142109a8b8c6a70a621b3a899c0ed226545be0508428a2d7013489b802ea2cf1a840bb8344a2c70e3c358915f8bf21bd28aec63b02520b1a0e7c62b0ae2198432741cd839a07740e7515b85ba12b4088813ca2af15ec10c513b8b3a017c1ef4827842e1c4e03d870d8e961c1e42387128aaf0ba4138821a81fb412c07e823f01fa38bc01b85730e1a162c826913b042e1d3438388270aae451481b513b8ac61574133915f22763f02386c0fd1c5e00dc8bb904f0ae6158c2af90250e1a086417682e905b63cbc80b8fef023a0b241a48fc122b23ac43aac04d037a04fa386c0fd1c5e409401b8557206e0eb42b987510e1a1ecc1df47038d521bd237fc1c301a9155e2ab91770ae615842ae86ff07520ebc812903f0b1641348ab84290a06142c36446ff8aae03f47179177209e15cc2b0855d0dfe40942c5904d22ae109c3aa8eb1009e1c0c10b821904e20bb406a9017037a3cba381c6150ac215742ab842708961d2c38187d108d203c40684755889609cc10b874b0e061f443aa515788623ac41398615042e443e2ed875da2721d3237fc5570ac215748ba87b30e1a1d4437f875d08511f0e89f85d48ebb0ee48bb904f0ae6158c2af858f043210dc17682e905b63ac479790171fde456408e82c906923f0237fc75d22ee45d43d687030e260ee437f84170f861a9c36447c381fa38bc21b8eb1081203dc3e1807a9a6b1fac42687288f8715842ad805500ba456a37fd177209e1bfc07e83b90f851d768bb904f0dfe03f41dc875d0f8710245df47b781e201ea3aec4330b1d1d5607b87098c2a11a237fc4ad094e12547979049207e047c384455781fa38bc0508eb1006602ac7e08265011e15cc267c217079f1d34383871b078700cc07b80ba81fb45dc82785630ac2157c2ad8d3501fa0074012808f0786154c2aa86210c4640fc7f783cf204a162c826915f0aae40dc05580a11f823ac401e916f0e921bfc3aa875d049e08e419d8f9705960bc4114805f205e0fec1fa84cf099a0c422abc0fd079e40942c5904d22be45dc82783c30c4240fc2ab8555011e00942b985610abe120c27b86150826443c2ec43cfa2ee413c1e18621207e155c2aa80fd011e00942b985610abe455c82484a707761eac37f87c3079e3ac4050915d206d0f3e1dc83cf0f6d455e8bb904f0786155c2aa80fd004a15cc8ab9037015602843848fc11d6209941e783bb22c641328abc0fd22ee413c1e18621207e155c2aa808f004a15cc2b0855f22ae1eac37f87c322bb104c27b84828f6f45dc2c747098ac2157c24a91668787)) (q (ReplayFast.packedGroup 6 0xb12946c5cb04bd48ce91981a6a51718e4289528980920232943c2a722cd4a161538344a5070474161528182b6135a93fc78b0dcd479e12191b323ce0d1a93dc65d05f149ce20f81890a2947ae8f5819ca43b1cec3cb51e78f221db2830c72d0e652d9e02680cc96cb05d427f4b6381761c7c3da4b5d8b5e2d5688b87ac969f08142a348e1a44a23825a1c04f22312cde02491ab005d2c9e1f08458954f42047a084ad20c12926025911491c3238493d8b3714922d0c55391e695fb1cb43d0839e92e3173422e48e1a4f649fc5a78971166e2bf44708b6713af17ac93948e194922bf4470846316862d542a3854303ba13b44eb8b5d02862d8c098921d16ca146c2378f431ede0da48ce91d3164d4876353921ca4ff14cc5a7527d8bd6187293dcb4f24f3082c93752778092051293ac55d0ad6193a939c6cf24e31bac30e526f8a66151a0cfc131033d49b621f854683470e740d1923f8e761e9231ad23f078105f631a867082f705ec0be8082a30f031c8c3526b82f605f40175269829a05ba553c375154d499e18182c6a4cb05fc8e452638b1a193a930c6e90d9d497e38f8828a4bb1aa4367525b8cce1bd292cc6350de9495e2fb827ea4ab16bc929d1170e95494635385290d9d493e37e8749043549363778292a497170c12d52498b1a444a923c243068d2bf657e8b4ea4631fbc25f4afd9cb62bf2873c18124392bf65a78a4924622d9c14f8b3703f20e04354838f054225c414c8afd06c623842f585330a86151c0ef9247072e0c544e2915f168613b430e86ef06220c3c11c91ff057e100c1e290e6a48f275c26d8b3703f21e843ce872d0ed62d0c276861d16ba2d8c37785f10262053c424816d043a0c5418889c4a46329241b1923112e2479c5a1523194920d8c0fb846316862d3c5aa85330a8e150c10584db09da275c59b8b5d16c64844098814f0f421e94396873b02d603dc0ce817502e62d9459386a72461491688b8824a487013c88a52418a66485a91fc7530f6948f68808310a4771acc28b5239826205b291bc65d02a212fa91ac6ad03060b041b052338e721cb40b6480190021cd2918c41703161452917c1770d420d1a916c2bd061548ae2c583cca45348341ce5227829e05ba912c2050a6e151a72dc2051cb5488e0c08514a443169c1fa521f83ce042a90ec4170a29486e2c08273232a48663ae85dca42f08242a3521583161acc28a521387c2117c37784d6a42307e4907c6fb0739479e10491a523ce275a906c7210f4947be05080d4a3d71cdc39551e783ea08242a4854709b613b42948b5d16c62d94098814f02ea11bc0d087390e6a1fbc40084bd0db613fa8f2c72f0f49477e2fb8280a3971f843d847618ec21d0a8d7c0a3015611728d5c06100c607c28d2c5190a8d46660ed8812a2bf17f430e515b87c2135a8a7c1290c760b2289ec0132237007c0a343bf8aea0efa873c20d23bd0a461c98290963b00dc41349e1a3f6479242ac1f713c1214e29d91ee90a30e4c8f5484f80722c72426c6a522bd212e10691e687ab0ed41ea48498716472a423c273235521161d49198907f16ec8d2483984da46ba419c3ab223520b6020914e8207011c08148118086456a407c20f22790e7e1c2839e84ff0e2c13f4415875a10521ecc3ab07b10f7e1d583de85f70e2417d428187160a0213dc38b04f510461d6841086870e1c1a1427d871609f21cdc38507350e661c28398872f0e141cb480587520efa3d4c04321cd0eee1d483ba88eb0ebc23a43db87560f6a1eec3ab07b911c61d7847088f30ebc23c4473875e11ca280c53b0a011cf63d4873c8f4f1ea43d347998f521e623c5c7a90f151dd63d487748ed31ea43b447318f521cc20edc81103b51cee408873a8f9b20443e6479b90222012390c8110e411cbe408872e8ea71e6c3a9471f8f361c7a38bc79b0e2d004640780109017203c40547fd901e1ff23ebc80f0fad1c76407871c8fc7203c3f14771905a1dc23b3c82d0ecd1fa641f87e88eff20fc3bf47ef907e1fba401c84910051f9e42487e68f2321243c8477d90921df23b2c8490ec91d1642687448e1721343854801909a20023f5c84d0fd51e3e426878e8f0721343c1482b905620ca404c82b10111fee41587fa8f1b20ac3c64179907205e2403c839100d1f4e41c87d28f8f20e43e3471b90721c6a3fbc8470fed1f4642387d08ab321142ac46fd908a1bf23edc8450fb51b9e42a86e6902b213c373481390a61b9a3a3c8510dcd1d1642586e68ab3204c2ac4743902a15620edc74503b51d063a181da8e7b1d1c0ed47338e82076a385c73d03b505e6399817880231c2c00847058e0a0042380c70100211bf637e80108aaf15f42ab520b80a244b21a2c38706890d1e1c3834689ff14ec27f44bd8a7a12f225dc53d097512fe29e84be88a314fc228440f875a103a209c3ad082510361d6840c88ef0ebc23b5207841e481a88cc3b1223147b61c791ec87a70ec41e951538762454a8eec20f23b9474e1c791d2a3b30edc8ec51bb8b7646ea8c6c3b52319467631d919ca2df0ed48b75155875245528cac5812329459e1c39166a2eb0ed48ba513b875644ea8a5c3b1229545061c7914085270e4c1494259841e096212ec20f04b9096e107825aa1c70ed487143d187620f421e6c3b1079910ae1da842a884b0ed42124423876a) (q (ReplayFast.packedGroup 6 0x15641ef862126551f8e3f18474988b0e3c1c982610de607bc9618c451bae340401b82db0b72117c10c84270e923694897844d01321042622c3ab0c460e3c1c982610b2e4ca48958559188a20cc682844b0b6e109c67953298e924b1e01b82db22ad31162cb83ab18894b0e1c7839304c236346c88cef0c2a00dc16d85b904ce455c92ad2c70e9931168958559106616ec2dc844b084e36a2620cc5518a230e46268c2b185a16e41d5859704ce188c16d85590e920852617d2530b5927662dc85588a2f30a428b89d90de24c9c0f684db09ae0e441c9912d0026005c028804b046a309461c856723a2310425b848d17d5276628b8c29188a08dc1e693270de20ffc61c8c4d185e165c4ec86730d2a44b49048031184a15ec170925493b34c9c61c81ef0de6117c1c7839107260e344ec912d00260054018804f046a455c61085650e92109c130912f187a30ac22680951b8716ec2084c45847231126c1ca0d1a634cf45bd4b798dfa1d2410c451798524c9c37981ef07220e4c22f8517225a004c00a82350aca109a28bcc29264e07bc379845f16f212d403a86ed071e07a41c88393225a004c00a801700620144027823522ee15942b3826105964744994851725864cec6c180f7131e11bc4c94b7996f201d46149327071e1bcc0f7839107260e3489683cd0026005400b803100a2013c11a845f22ee15942b3842704c20b2c99492c31b8613c411b89c51a614cf618e8321174934c60f786f308be34c499dc0f7089a26326e1c0f71321361611a801322592de63788c29264e07b426b8a0716f2370c6c2859700ba0f7c3e08753225a2fac018805122ae04d46574b7998520e3c1c8839316f244b40098017046a159c1654b7987221bc4614932703da135c5bc838f1716281c0b1912d00a2326c1538b48a6731f843de53378af6495692a91568e1b1c3410b53358a7e037c0ed493992720c7c49d533384b23392998c25b19c94cbe2c28ddaa65b1d2489588328fc71f8c3a8532b896a474468d52c3995235fc6798c3d1a320eac132809300ba0b64088801125854ca66438c5918e6319463b8c2118c20eac16c811100ba02648ab801180221d42993c39107264c962d38071046904ee02082e102c204ea991c565003a08d2990c5c122dd4c7e2c5912ca63b0fec1e9531b8b024c6610d875d22894c5e046801d019d4c563a98218a6271764414875304294c463a487510e9a44bc38e9139082202ec23185d8a61f161c986c0452617086c984c7510f662012983d23f03414c1604a87510e3a02fa981c59707b14c06281916ea5ff130497ec06707e9104e04c85bb08254bee33b84a50c894be62c69152a5ef10f489652f5871e0e44979c1290c760b2a978c04b07a14bbe027912ca58f44e42eb4ce18426336e38d80ba99ab10f41e8475f80060014127875f05751dd63ba86e699a70e3c1c992e8956b2b2418e8ab499970e3c1c9924a999306f41c04cc78d8a1a52662c6310589330e1c7838d0701325692f80be98bb024c05f4c2999aa331461482d905a632546648cc719b615ec0a181bd18ba00f410b8cc30e371c6c3a64cc3871e0e4c0c781bd18ba02fc0478093012a330c66985cd04c1331e66a8cc518520b6c67082d319920b6464a838f071a0e040de86c3258d30a666d857b1852332c02291570ea21ecc66352ed87220e34975c691067133760df90e8998f20146654c29998e30a49758cdd19b615ec6638391071a00dc8ab874b222e4b9c30a85b2a5d74bb4028804f25d54bb60f191190a8d4bae1c781e303d20e349758cc90d8e071c1c052eb992a31740f181e906c6065413781c5143d4ba604f8258827704ec3919156a5cf19cc19c4c29847a30a2972c58b08720f32971c59700ba0f7a970c58d07a54b7e020813b25bb1c8c10c52dba5a208fa96cc59723894b5e30e92d587260e3415152d389824752966c629022e11d2965c049199f047c0a24cc787220e3466389c525964b343788cdb0d3208fc8ab874b222e333c66592d18b1a4b3e1ff83d2999f0e441c689c50ce6333c1c8838d162b2c544e5831d1651333e1fe91c50b2e333a966c6f1006200dc0228c291996163488983ff0d314b2e1c8838d198e4b264e292c58de21a5266ac38f07220e34162915d250618c466a8c9519c2126417680410b0a08643a7882b258a19cc19c89c5198d4b1e66e827318b94b161c78391058a187c318864519c14aae31791d8a4b3138495546398c724962961c04104254b060f28516a57f032c10081caa57b01f43868218a1f707c495190faa5770f5c20152b983161acc28952b781c2038c01752b590aa4836906839ea567082c2a352b18cda0c4a957c2050a894ab61048548a557053c32b84bc902b1e1c3c947918f2220528b5c09f041e45aa17dc321029a196417d52a9a552415c33d90e0a55319dc33f905aa54f056c26c52a58cae1a0a951c127024607c2950d1370092050294fc38f02fe07c294ec17f06bd499e8789266a53708ac1495231a4621e824b8c25d0c0225c294cc60901da117a93dc15124f54a5e0288144a4cb027c3d14b5d96ba20123d1c5c304b91d9e1be92648ec7090c1b382770ec61d9c3b587a304fe1b5c1ce529582fe474a949c6310c9d46e60ba851b2371479e35091e6a523011c066528ba5160614161528f80b608a2945d15d2516) (ReplayFast.packedGroup 6 0x113489583dca4db0aac614934926a610f421882af267d03ce614933b01e64cac936934998524c8c1329348a6574cec0798c292646351c1e7857b265621126a3cc6f04ca33aa079d33b22d20f3c2bd8c29264e0e0c9c68075042e1d243a8874b22561c543d99117108a30646af8c6f26fa0eac2cb8d4726da0f7c03d85af03f6053c37e80f3022a045c9c7c73d0fe649629c6d169079e15ec10b9169079e15ec3a887b3100a4d3c61453838cfe16ba99dd16918524cec9c1934f26870f3c61493271abe165c2bd805d2686085a9c1d33b22d20f3c2bd821727030f3c2bd9308a67730a411c9169270230a499183cf0af60aac99388050f5644bc9958c391856099c6288437187a02642dd844d08214cae3da875318524c8c8b483cf0af64c9c99d915719de3104133932aa70330a499183cf0af60aac9938d5f19d6099c6bb84371882358c8ab80990b7611349c08748a2d330a4022803d006e4d4c8b4934ea6a730a4936c239184145a61558c29087a45a22e7cc29079e00dc2e7803d008a0004155932724da357c63784370a9a358a936cc29079e00dc2e7803d00020aac993843d085e31cc2a68c76a2d308e46c6c037007a01141e782ab18524c9c61a8c2118723144218911f1879153622683dc879f30a411c82ab03c60f3c2a6926d1bad1536614854d04ce4e422a6cc4d079e15346c693551ae536369c483cf0a9a30a49938d8d189a00dc15584311b4a11349c18d010132099c8b484108a9b0aac9b18581087a375a1e7cc4d190e0f3c6eb93530a9a4e3a9a9cc8727260f3c6eb8c4d006e0aac614938d270634042dd8da5085e31046b9935304354e4e614826527234c8c680538f98524c9c6c6805d0556152c9b1842f1b4a113404a937907b94e361e78dd7190e313401b821718524c9c6c682ab0e921d4489787b3108a35cc2178da5089a025420843cf990e3134139938d1b4a02541e782730b0200dc10b538d990e09cc2c08c4d006e4b0c680821701260f3a9c5c71d07854e262dc85b71a024b0c6d2511f889a001c88f911ca5af1bcc96b538798c24b0c63b53858b2e16b29c1d323185149162ba85970c2a16b492285d8a70344bc208537f98420174639537d986a01746af537b8b7620cc9bcd11f08214d0602e859726814dde020803718494dd631791d0a6e70c744a95371837a03529b7cb6b06422e629b6c093012a33ac9618d62a6d70b8c10c536980720f048cd807aa6cf00e43da87ad0e2e445c03e832123894d96190832915554c8e1c783910726096c99182588a2f1c546a342ab8a2e0aac9b1c57b0b0e35ca155c517055630a2399c7870e654d862ad93598aca17ba96cc38f072204741655175829e4a946cad14902d9353e2e091749a8f017403e4d3f8cf2238268dc04102c24af2155c2ab18824cc49938d5f1ae64d3c2cb8391071a00dc10c874b222e16bc33989c5067234b2620d35d1882344c9b182d31af61b0c6a14d0d81260042620cd0d1a360b4c1668c41008a4c9c36186c11aa6351c6958d5125da353c24d83c1267608ec6184c41808a4c9c6ca8ddb1a7e165c11d8c5500ba31044024d1ba6ba4c9c69393591a3e4b640228d1b042d4b666658ce504c61b0c6874d1b8b121d443a587b3222e0f0496c86730c9e18bc3608d1b091e3472155c2ab26c234369ae82db05c608dc686536385b6344a9b0c2ab264e4cc46af8d730b2e08e461a803704321d2c88b85af0cf208dc696535f8c6a0862998c04526120862155c2ab26614d1602e816100f94cce24b8634a6630e3c1c9935b26ba348c02293330aca4d1410b826726614d169a2823918594cce022838f07220e4c11a801d00ca30b49a2821704ce4cca9aec38f07220e4c16282c30ace007c11a535b871e0e446bd8cc51a254d661c783911a2e33146ca42ab855635cc11c8c4d008a21143da8753046e08641668d38a6af027c1305355808a085c9a9c75126a31ecc422533d812602ea155d33d05564d3e11c8c3485570aac99fc23918a10aae155933f047230f29a6d1170b594cfe961804504724cfc615530da612085a155c0450752173c20585b7055e4c34155874316d31d4c10b45cfa64e0e441c985910b2e08d40328c38855f1bb41c786f307220e4c9a585650b9e08d400e825885570e3c1c882af05562da29a5c38f0726099c12d9349847230aa99ed327071e0e3499e8d5f1b22011440287b50ea6455c10b82d905a609cc6528d47199231ca99fc267267e085a9a3c61517894d1601c933f8ea21ecc8d8533d8b2e017401b933d1aee4cfc9a1c7490ea21d2c8958715222e4d06419807b08c616b299fc38f071a455c10b82d905a632846a1838104e606f4637533d908a4cee01b859700ba0e4c1c687b50f5a1c5c88b807b0b5a03c430682a2a6570e3c1c6915722b20b641698c8b197633246ab5329806e165c02e8391071a1c443a4881700fa455c2d783270ce60ce469d52c3871e0e4c622c5cd01560982620c391071a1ed43d687170ea6445c03e91570b5e0c9c33983391a7d145e6149327071e0e441c985170ab615cc2ae855f0b1a162c11a8055003a007c0328261059631046228d951bb6349c6ef8d090756165c01b85b904ce085c3a4912b0ab20f7c31484b523a236ea622c38f07220b2c1c98261188a345c68f8ce51a460eac2cb80370b72099c10b87492256)))) (q (q (ReplayFast.packedGroup 6 0x68a3a1ccd3192e12a42568cfd0d8a3422123ccd30b0e01143a18ce5192e0b641238cd31a011d0e68b87431a3e326c69382ed15fd345e3a18d1716252de61248b7895ff161c57f4d1785b60b6465f4cbb84862a825bcc587008a0ea410f8b788e87345c3618cbb1a46161c02282d904320ea43a14d33a5ba04f2157c117055d345e1338d0e8e871d0c3a44d0f8b0e01148bd83c0877f18d410d42af8c5211da110c2450442350c6358c9f055e355c02285871a1e0b6410c87510f660ea41df8d5290734cd440942af808a161c6878c9f05b208643a483a9055e33a43a184a9095a35443608d5a8e8703cc1c7839107262c645928afb0566345a110c24503c607a441c8c6f18ca31640e280450b0e0b4c67c821b0e921d443a9872502220ea4079932b05e631a46998743067a08846304743871e2c9409889c6844303cc1c78393071a0acc1b48af50442087c3a186fd0b6a023c1304d3387220e345218811094632449758c7e99f3098c1388c611996322a41cc245107234cc1318cf89a67091468982d3071e334c9a58cea99f3334c6754cf582c601f2589c587266520e61c788391626326c1698b25067a4d4a589c38f071a0b9c5928b2f06ce2a8241cc839193612b469384a91a3a0b9c2c3804504321d3489c8b1304c61b046918cf38b721772589ccd319c920e6079838f07220e34169934f26a6125c25684a9094620e41798b12907333d42c3804519e620e4138931899eb0abc68486c119f920e66ef8d3b1b6e371c682862f0d224d5c41c4cf399e64b0c41c8dad1b3a34cc2ae856b0d22193a679cd0919ea339c67e8cf919e618bc980869126af1574327535399a6325a9a7c2d3071e098c9a5c33d15314d263d38842a6870ce433985aea60310d4980533f8df21a0c42187a7073d4cee37c839e96b313e45ac4b1396222c4c1b38a96a6570e3c1c8838d16222c4c1b48a3899bb047c66e4d8d8ef2089a122d3631b1a33bc12292f5196e36cc99582ed092e4cce022935ea65736446ed5327802e4c8e01280d0a64316e42ec5317808e023496cc01d01a149b60239316a2d3005c01280ce9b77005c6d4c02501a92dbe190832916dd36461c78391198936361228d729aff0bb49ad4d638c42191a68bc22104961562677c391071e4a0a620d315106d20e61c7839326ad0f3e02d807c848b0e3c1c8928310724bd41c78391048a32b462c83cf092a331465f4c3981e630a610e8075047d0f3e02283a901e616641c8838d079e309402d884f0f561ed43d687790ea6445c1149157238a0c6c339833919390f3e02280f30b320f043d69117079d2bfe02282478c6a455a122c839008a09148ab87510f66091c25683c0848f01148ab92f5071e0e449998cc51b75091641c8045075203cc2cc92f5071e0e441c982ed05860b14012861f0ad618c41308d091b76125c31a821707821eac2ac8245048e2bfa41cc2a5071e0e4441c928326b60bb46504839a5ea359c1d78c6f01e61664152838f07220e4c1619283058a4d6c08680251942187c2b58041093209848ab8ceb0e921f6c2ac84770b7216ec27b8d771ac6173e21b9320879f16b43068393071a041415142af871e0e4c2e19356855709cc10b40f39852173c0798045006e49b49a740f398524c8c0798d910b9e0abc0798c2905564d7469142ab84ca0aac1e7843d26750f3e1e7857b185231048ab87490ea21d2c89587150f66445c41c8805269d20e61e7857b18524c9c9a088451abd173e1e7857b1072173c01b82170e921d443a5912b0e2a445c9a045cf855e03cc1e7857b055630a461c8041007a33bc2e787c10ea60854620935d087a3192677c0f318520e441c98d2318a232ec03292d90ace08d261cc3cf055e20e42cb857b1852085c3a8874b0f66445c40285ad0c1a4d3c99f82ab18520e4c1c6843d047245dc151483981e630a49938d16855f03cc614839107260abc961883900ea019411a8565269630e42dc8d9098730f3c0798c29264e491468b4839855e102c6bf883904e6099c9c348398ba20abc6bf8d8d25860f3c2bd8c29264e085c3a59117230630e43a591170ea21c741e7857b18524c9c30a918326a620e46774d7fa58603cc1558c29086235fc1338d91a6ba33926bfc5d11b1a0f3c2bd821727024d0c61a42af81e630a499382af1a2f4d7468b42af81e60f3c2bd8c292306205c89582af248a16dc9ae8d18855f0f3c2cb85d11852099c157932319e6153602e854c81e70f3c2bd9169265635fc10b874b222e460c07982ab269210c421e8c291b524cfa6bfc0f305564d24218843d265645a41e7857b18524c9c6c88d7f0c2a16dc5b4c5d916d220a29a4d349265645a41e7857b042e1d2c88b9183265645a41e7857b185208e410b87510e3a1c549938c3918e64dee1e180f7001201ea9a4d37b265645a41e7857b18524c9c6458d9104724d24628537b855630a41c9838d047245dc2f582a2a6a70f3c2bd8c29264e4e14639534980ba209e07b8826a65703cc1558c2903c64c8c995933b04ca09cc68284390a8d4cee936807518524c8c1e782ab264e31cc630937f04ce322c2178c77089a02649bd532b879e03cc9368c29264645a42bd82ab264e1bcc1c9838d087a10c430e82a301e236a41338cef0b2e017430a932980f647342d64da9879e15ec61493271b224ca46d4859700ba) (ReplayFast.packedGroup 6 0x445c9a08edb07ea12d43a691390fb6044c23c84f708524644770424b8226099c1388e9d1d8e097c19d834904963a92267c013002a005c01883c3093215742b984cf0e12085c3a887150e3a03dc040807b00121952384c11300620054137826521123fa412f833b06924034125c62905b2092c15d46558262140603b80b6899f004c00a801700620f0c249848d0932064408985730ab60ebc13982170e921d2c89591170a02133c2cb805d16320f7c37e8673096a025427a90ba899f00c413982170e9a44e43a887d70026464485783f301ee133a329c0f701811406018857304e6085c3a887d701ee157400a8427099f112c38441918226157c2ae85730ab60ebc8708ef71cbe09cc45881908177025405d4191802646543a487db0ef2044c0188015075e06447d7805b0dfa024c04a8fe7217a10a427b84cf04f2089c2a9859d08f242d425a83f4899f005412e4191802646543a7878d0ea21c943a487db022600c41d784cf046a0bc411b905902c20cac09c832f03f21be40ca8191073a1e843d2883d0f361a0436d86570ca6195423c85590b6e1402267c2790506211c7f343c38abe15cc1e18f831f0a383473c8af304e646543a887150e3a4dec73c43c3875e0f0c7078e111bc609cc3108761232a1d3489c88268787157c2ae85730ab630e42678aff0ae60f0a413c6150bb50f0e13982170ea21c7441380090785209e139882695ff3e1c7b4862118e610a421387490ea213dc225912b0fb61c545bc8f5f07ea12d423c80f7001601ea267c3af012a133c7c3862118e61d243bb8c9b0aa216ec7888aff1e420b6c08b82bb0dfa0cec02d826105063c1257fcf8718e61d2c88b87490ef22bfc5928c9d85e20b1a57fcf870b5e3c1433c8aff1e69326e6398749225e188404a83af0ab2165c7af83f308961042639cc73258e3c82267c09504e6133a61cc55d0ae6156c73d8e7d091630e42488e750e921d443a6874b1cee44ac38a9139222e326c9a08e6e99371de464d8c5907e60fd426491911ce210a4284c50908aa15040f84c9b84ce399412e82790506398c63fc59900b6089a61cc55f0ae6155c96382171cd6399c1338c391cc91f8e31081170fc64b1a639c21704de09947a38f1118730d241644b7186fa0b223b0c55f0ae60b6c17482e31bfa38046ff82c705920bf419d83491bf237ec2cc85b90ec22dc25bcc59700ba0f722a6c5970a992dc62dc826d23852d6635486ca964b16649474b198b2e16ba3abc55322f91c063ab8700918709cc16c82e71c46391c164833b0692230c70e4aff85fa0b1a458c031002e0b6417382e11162402c843905905fa0b247d7834900b63f9c686821695f74c543f2464588ea191457ac4b50ce613d2579c27305b60ba478f8f4505920cec1a48f0f118716e410b91a9238522c616c82c720151dee33792a68ebf0074213474587de0fdc03384088e87011410d4635812a16dc88884108baf00f401b8dec849f175c2a782150e92448c3bb824e8baf0adc3af877b0e9e084a2cdc04d1b52051a1c1c587008a1bb40f48c6507060b4c1668c6b18d21b149768c8318fe126c2cd8c7b2556145420593870c6a161c02286c3042e099c645459b8936161c022859b0bae0abc8e583c08baf0b4c63586c31916161c02284f922fe4e1a2cdc49b0c69092e125821887070e0c63586c51906161c02280f30b364e1c2eb8c7b0c5e1d0c24d8c7f25da4b4c6348c7305e6167402f821904521d5c3a54743871e0e4458c8b2505622de22ebc48f022e2de22cdcc830dda07a42058515255631ec2478b588707161c0228cf926150bde28191d8849f0adc15a8555001e093a124c0450779091e02282188443091411082471a2631bc650804105b204443a18d6b04920bdc3a4936304310bde07981ef07260e343bc87770572154c30f86290452359c02a805b00be30d46af8047020a0ff426082a308fa47441f88b712645092e3bb874884932bec6b58c6f19a633ac1228d1305b2010460c80f3071e0e0c1c9838d05e60bdc6968249049635ec34888c315e62bd4470834105661b0c37c8d770d0616042dc883b04321d143a4859b0ab1092e6698ceb095635bc0e184ab1ade0e4c3638d7704ce287409889ae8493091468980f305e634b46378cd319d6044416c804106c60e3410f92ed1af6161431184ab043235bc3a4874d03861ddc89c82bb0d8e0cfc1248243049635dc37e85d711222bfc4584afb848a344c16c8c6f1872091468982d907262bea3a1cc6f048a344c65082d907261d0c57d8c3999a633ac1c78cbb16491d0e65084a5093e35ec3628d6e848f0884122824718b2091463282d90e862c4a5bcc0f3071e0e441c98b19164a2de457d4743895212b464186c51921091e1238743193612a42568d1d0d8a349a3a1c2470e8630e464e84a9196d32761238743187232dc6e684ad0d8a376a61cc0f30b32330c61c8cb3193a1b1465f4c9d8b0e01141d4862305b6125410c8cad0e9215642da85bb260232a261cc0f30b32161c0228391094e126c65f8caf25da327417982cd04321d243bc8777044a08a461c800b00be309415a8ca504860ff45564cc38b0e01141c8838d05b212a425184ad04321d243bc8cc30386374c6df92eb01e6166469b8c3905e63124114804700aa017c6c48105192f0ff404641a383f2068a57fc1f90df6)) (q (ReplayFast.packedGroup 6 0x511c5235449825e04c45ad5447826a2a12a1cc6ef28710306a2380c1143d511e0978131154136261c48d88a88b0174971919da33a01eaa21c12f02d951069f58caea87f0774289543d88de12f2a1dcbe309c62f52a1cc4f30d2505be69a816ea86f13b4940543582aa120aa19c14d2751143e28a850f030a47428f5c12f23d550c68f29390a85f195c25f51eb83ea47ac0b6542d8a521452a15c37714c550a62cb9336a7c301749f09384a84f1bcc3778313284b0d4c0f8470d806e1c32830d06102d9508e09281f0a83f0394a0f542186460c7454b541f813a02849c984c908b550760c581830905506e01b93b900ba1c4aa0cc16f22921a0aa0bc15b062136366c68748a82b007c046530d808a4c32657c59d195d504e0ef84d6a823077c2a453f5824a4fd2a07c03d18724cf205ec03d187202f20e8cca51c220b6471141a5834a07440d3540d8082085aa05c1d503410efe17684ad077d50264fa8b9106522f1a041c1830105501e21d9114a7db02749f6540583861102a01c52d0d9150060c58360a337466c04053ff80b64f5a9fec59918fe449689285aca7f713cc19c53f9a6921a1a9fbc641026a138c7be44c980de13241fa53f586960b229f9c71100f54fbe37593eea7e33d549cc8f84a7df14cc3644dbf802636fa9f6c1af01994f7602693dca7d71d643df913aa7d3138491353e7813a06bc06a53cf802a4f3a4d9c31f13654f960b681d503394f8e0e180d2a7c3473403d53df8cf2436a9eec1bd027e4f6e01280cca7b304bc919c1f52465030609a8a2c817b030400180bca7af00e403d93d5a33621129e9c28d0c154f4604f80d08b3706fc2cd483b8f0620ea9e7c01d01194f3617f8121058d4a9e953807aa797011c06853c980ce0fca9e3cd0d100920ee41d8682a78b029c12e4b5d8af22d72989c58126254ad60ff92b4a2eb13848ba518183fe46021c1c24507050f0e01e83c284d3024c13446538066194a68dc2e11a35499e0369266a78712849d843bf8b0e0efa9e0c10525210aae01e82aaa65701049954703871e1c0a67ec59919f94efe01f83c0a30715d48c153bd8afe45128c8c57523214ede2c393b6a73b055c9ce53bb86ea48429dcc0370e11175e02285d6a1cf14bc87348518d622142427c3a9109d4ede0228804a76b15e442253b3809e10c48f74835893220d29d8c58307814ebe28184288a030eb404a85010df94eb620d80e908b54eae024858d07f6444a123c579048d4a063379280a753196417c53a78a562d3a9d2c06f07e14e8e2e2842aa743167c1f9539f80d607c29cec23106214e6e06f85f708a146061cb918110914e6625384ad1efd3c6e78d82db05b23d8278dcf1b05da40029cbd39720160bb478f539785b60b647c2424f81e634e46808d1f04c60cf4179824e87070e0c63753958c720b229c9c0e503e14e460fe816ca71b08341d985a701ad4e060fc81ff03fa24ca9bfc8070fbd27be4f7937d165e04bc4f5537d826e04c44e449ef934a28f409a8a5e93db27ac4f689ef134a4dee237851b1edd4d7e15382eea6bb18042b853578a4e105c2a381dd03c21454375845c877f01141df5353813e097a9a7c6eb0d914d2e10183a6906b010417688349a6701046995345837a476a99ad2a50fd620ea995c2e104314c8e1a4809f0506096298cc7bf0ea14c4601a9344827715ec170813b0016346a985cc2f04314bee0de8b669ab701046ad52f7837a050a976c7af25bb44e42ea52bd837e050a953c7790e2148860268144a43f027c12e51c38b86203a8d4c2790449467638b87c0a2ff00dc02d92bca2fb16243274cd58b16013c66a517b809e444a8bcc8170b5545861fc911293b315d44ec5151864644460b691e5073542ee0128015028109a6134819b017d2d565aa91c4a15f016c58e4fe7854608dc1494e4d84de0ba47264f69889a37f27afc57522f93c3e17188e09dc316642d64e5f8b86097a728c03d042d39362bd8e1d807a086a157c4f9055d3836318811d05911d0e2c387429bfb017c2ce83dc906b188441a91509bf7013c2c592f69bf310e46f6c58b2415374e05585cd0855371e31882c89b7f00740664db7863608926d6c349070136a608e8144906b20d43234d9d81be495a3fbc7f70f5936263508791250d1c3638680809adf188c1e08d6ba2e61ec26afc3b72339356e17682189aa31eb488b87b50e2e1eac89593409a7717042114d3780ce0fc229bc537255d348e359818b06bd345e03892209a1b2d542d64cfd8af24e0a67cd2a323a1330e0ee921e997715dc97d4caf80be089a656c273105932a61328e1a994b0b6c1768dfc993702542db93109163170c4584c738ad6097a61cc71d22f12bfe1a491c695e71a4c461c6ef0c390f0e13983c291630d2412f48478cee1392413c6a70a1d1d862e185ee8eaf0a0c3d147098af6085a32ac5c1084d133e17691568793173421443c38aea460c125d253042d0646027804b00a200c400b80150026156c2b9855d0abe16342c583cb07922efc1e18493091a12640c8824b1cc237dc4618273232a1d3489c84cf0aaa4582267d1950e96445c3a691390e921f6c13981132322394421484f708f212d41fa91831c99092e0098015002e00c41e18493091a12640c884cf1df212642b9855d0496085c3a591170ab61d5c12582170e9244ac3a887150e96) (q (ReplayFast.packedGroup 6 0x1bd2ab2d563085615742e091130891558e22384432ac3162c889555f841a0a4a59dcb4112ce118c59d555da266471c149524da49a0c4aaadd2b3054555660ff839c8eeb14fc1c585f70eea0a02391c04104321c8c09c468583fe1a1284bd0a50926425a914c1ff245203eaaabc62f08f954cea9990aaaaab14d4957555385260a8a9fcd3f9073d55460289114a9c71e843ce87870f1e538c17c554f846e0c4aaa6cb5b12d6118c5a8554b80b600460088212a3df0ecc8f748358b0a20d2933c12124cd4f4e2e393d2928f07ec4a3542d8d4e50b2a19c32128654f0e01c93c2aa9300dc8ab42ab8b020aaa911c6a72445505e3379416a52b0df494a45018066140287dc3b321f547be2cf857099c300f46704ec5aa863b1221ac43523dd3a4613982671d21550e1389542aa8f171421155458c2a2b7aa80cabf2a0228a27f2cfe51de9550e13982671d1d4e8603393a0aa8327848fd84a309123dd2a9fcec304ca3f3aa9ed1c7088544660259118aa77162c1e955398b3e114c9e453318b0e4cc2a9bc4991d9154d65ce837514e954ce86784971f0954c637b9174a7a716849e9552f84ce3f0a7dfc5b70b723efaa96c57b00ba1c4aa95c131281554a675b82651f89544e1399512aa4f52e4a374dc38132370aa92c26f04c639fa7e5cebf04ca3f2a6f3c2631bcd48069008654aa47162ca3755219e4e3cdc24a8f2caa3f10ec364551d8d964be436750478af6438272cc57b0b02161c8544e4b9c9612b424b90469c9740b424c90229c9339247018e07092a3842724ce49095a125c72c4e499c961264724551b8c46191aa8cd165082154161b49504aa2f2efc5e18bc714ce2b2c5c889f50df25262a8ac60122de531aa89c2671bcd3f961328fe4995332a46fa551180b61c4a146c28d29551c4e01b87130431543e7ea826320cd466e42280392335533610894cca9b318eca6c4ce181260994670550d8082380aa85c581043154268468dfd1f51541e1338e149573099c7de4a5594aa296c55e836f17012ad655a89b494ab29541ba836915712956513836714a954160b981a293672ad44d989bea9a309cc82b548986425222528d4d114a11e563ca87711b39540e1398ec29d8b3b141328fd0aa030da41ba8aba8d0b1be4342839ea9ff0dbc5c154fd8de64a8e951847ea9a30ca4a6854c18032009c06a54bf8412042a5eed4bf29822f5c26f8bdc9edf3dbc24a8f52a9f7161c9ff54f98af6503aa7bc6fb073d53d62c3930ca9e70c7c19489dca9e3083411f54ef841246820cfc1f5033d53b639d819ca9d7058c79254e98b324cdaa07c265281d52068f6948123a5539e0ef81eb02152946528831d135948761b69167243a46e2a72c3870cb20c6c15386e70f161e649d494e383aa0d129a4c53308911a169a48684a9c3017c114511189c24442a6fd1ab12e51e263b88788834f04bc0d34f6d88de3db2a6ed3492549251e0fe81f5128d536e79282d91fd55336a66802ea9a7534c4f354d98252120aa09c5290d912506a09894112fe0c9c49d494186460c944a0541391c22594194893692ef504c2a44973808e023249cc97712720ca4190897292ef25fc4a0831d12ed535e0ee8546a7cb07d409793e4a9ab0754a5954d3864e2ca2a68c9a5063e268aa67c03d1ce9533637994238242508a041c1870105532e2cf83f6a99318c416354c781ca116aa62c0370e26084aa61c1970179530627184e117a152fe4fc89fb09ba2802a5cc55b297108c6010801d002608c4880807285ab0b547fa42dda03e3c9416e8feaa97b1df43cf4b75829e05345ba5111829e4442a5dc329064a272aa46c6f90df62f8a0d3c373291a48fc0d354b98aba182a5c7c17502e62e3aa5bc657163552d62bf93d6a96707e41b9948d247e0672a58c09d013607c2a57c04f019952b6379949b28b2462aa55c5c704b952a6153927aa94f029c0f854a5a3ae08d2a51c013003a035291ac02d005648d48f454a18cf24352a4fc529242d52761949498a7df17ac9f7547388de51caa4dc5c704b51fc63f887a4a9330dd4098851b2815525e3878c7ea92b053c32b946789c60c9ca334d959b2a1a1a527c12f026a293aa49c3ff0881524637586cb087e1b32a47c37323711d163a28400a91b07e41b9839aa917159c2b5860aa81707d41cd87a10f4a1cb439d940aa913053432c9450a90f0c8c470548583be1352a41d483143e0da454c548386e60d9451153c586b64f141ae5481830e0972830c14f20c151fe37586ef057e51ec1894839829a196441c547d89e64ab2a3dc1e506c151e60989450a8ef0834108830ca8eb171c90f540ba81605b2a39c4e324b251c625887e70fd951be2de85eea8db00dc38993b8a6bb18149ae546b8df651a61919110a29345249c8511183fa4442a33c1350c825142888c12f06e64442a32cabd063a2ab29b2c3b70766134255ad3651569518e10883b70c7615c243ec87b10fa15c245fc8bd117e15c2a30c1b101a9517e06089b1137726ec09b899e8d1318bc32746858d121b54342545d802608d2a2dc0ef03e150d626b943509a15166051825ca57701d495d54578f0e0be2a2ad45506520c944d85455936a0c9c54d545382620692911c531244551466ca8682a89f0d2412d4d898a763622a26c025003e03baa25c4ed0a9151260ad8312a88f1b1c9594a47a892) (ReplayFast.packedGroup 6 0x1f4423380f71bc237746ea84c11b46110c2538bea9bbb14ec6ee8db09bc314ec6e08ddd894e14726eac4c10abe156c29e847d23a2007c1fb83f5082e0ff45f584a71895372e3dd912b0f8e1eac2078003100936f629e84a10cee0eec3fbc7f709c9352e24a8d409a9307641de858f1a92352a6d7c04d22d205026a6ccdd1955352e2b98045100a561c3d580f10ef244bc6a58d4c9b2f13b48d14d4d8d8e48940698c6d05d24cc26a5c55d0a7e14ec21f843318f2103c004808f0132318c12e828304f2449c62f4d498ae6011467188050f561ed4895912f0ea6139c72688111a921b1c6a54d4988661b1c29f853b0a7a35346a4850317862f9c1f08bf298671b1c61948118a7e14ecad241d9877a0764408463f8c7e15626bec1bf16cd350663e8c5b18ea4b4c640482f85da4cc2408c5730a76313c4088dcf094e56ac42248118ae600e46718db50abe20448ec8cb9105b12b439348118a7e14ec2818da7108a1eac3d6912f0fa2342c20784671bb202540788c89087e14c406941d9877a07642e8858e8e4f14fc29d853d17a62ffc60386e587c213b420046198a7614720ecd5871aba4edc3d5912b0f6a1d4c393912f00ea14fc29e81d91972186402a806707b6363a30cc573008a338c6da8049276e1ec440487ab225e14ec6a08dcf094e147c0c7910283b31b9429f853b03a6076436c882d0c3220bc39080fb10aa0994058826f1022340c2078d551a420d248e38da69a83158c2b0855f0a7e14ec024811f23b200bc281808f081e369a671c49519c534a6abf880499c70f048e58c92998337446468dab260236e2649c53b0a7a18842384afb8a7614f4310849115f64dfc2384afb8a76124428e447389320bb4239804115f5315e050802e981f027c0174435854203421f6c0f72b350ef66ee843518ae303c6a083bd1afa0fb4660853d19260ffc1fd8dcb1b2e059433f84e709d21fec3de4c93877a35f421a8c570096303c6a083ed198214fcab08de10c2a15d42328dd50fb110d66ee8c0f1a820fb46608161077a35f421a87d90e2e1d4c03f80f7192637ec6f085752655303e6078ce29a1714fc29d85b70819338e6ee823d18ae10d61de8d7d0a7e1194233861501ee10d2607cc0f046e338a607cddd0f9e44ac2738d970fae207c3ec871707da330411e8c57006a0ef46be805b0b3201ec03e8f5f01ee058c6f08c931b961ea61fc8cd489cf14fc29e9302877b0fb4660853d2b5a35041de8dcb09461ea43d887fb09ce058c6d743bd87da33040218d0b2b5a35041de83ed1982303c6de87ab0f6a44ac3bc87531bba14fc29e8d2918ae0ff48904d2987da3304aa482d91a52457411b82f1164a338aad6c3ed1982010c6ee8579100a1ed46eac753265536be11e8c56877b0fb466080430a7636bc6ea84a9077a56ae3d895a390121472ab2c4c117a136be29f95650f561eb489787d108ca36bcad18de09b5f14ec6d795a98a522f0a6d7c53f0a7610cc21f8daf1926569604a840eaacb0fb466080431a1720142bc8ddc981f010c24b83bd239611ce29d853d022611ca1f6cddd1a1635f41f68daf181e1f3c29f95651bc2567e30a8464aacb342c6be83ed1b5e303c3e7853f0a7614f42c58dfb1926119c04a80f7081e315c3e2931d0f7244869818d96983f10f40694c0f8a7e14ec897840d081e16dc04a84359bc237ec64943ed9a1635f402883ed1bf23784ad2874b055610d464943ed9a1635f429f959f1bc20fb4aa88ddd0c2a11943e7912b0a8614f41ff83f918ae4b8c6cb4455823e00ba1f6c3ed1a1635f40288e5b2206050408d814887db150c6858d7d0862014429f853b0a7a0fb460084ed1cb64484ab243edab3e37846858d7d1bba1854218853b0a7a106c1f6915f181d0fb6acf8de11a1635f46ee8615192601441d88c1f09da444cad4856318ae56ac22a83ed005e02340849136ab5714ecac88bdeab5314ec07b9217130d569e5e2915f1779569629f87d108ca568e30a8ddcab3f342c6be80510b1610bc896530d8fa6206a685d59f18ae161c986958701e203dc6858c92ab43013421a55878a7e561aacfc0490a7e4edc3d587ad2256445c3e8846701e2567c29e808d047208f46ee8ce31a8244ec67e8d9707fa372aacfc53f0a7a015403383db1b2d561e9db957faafe119a6aec53f2b0d10d60df84349a174cc42c380390a7620143d8880927ba35741bb82631a1614848ed81bf1ba9567633f85b2ab3700cc03d53678b32016c3d593670ef24a3a8d7c5fd235e1e8aaccc5292565565e325864d26b956561c886650de90f2605583c8ab1b01c4ac655938cc61a52ac8c5fd0a8e078422f558f8032009c06850eba1d608d278cc2ed05b63c62ac6c5a707e54a361a8928cab1718dc31986f4ab1316648925587a76e55fc2325585854e4872ac1c1f503ee24f2ac0c0f7108a11acabfc7d30f5d55f6316862b0de953760ff86f929ba0e7aabdc6a906c1477e06f91de9a6b04c426f816d1a6a12f2abcc7370f3e0e5aabbc6610cbe15c2abac5c326a51a0e0a786570df20e7c3d0872d0fde20f49c8925909321a0aa17c14f09c250baab9c4ed07c2101aaaec2a301da1824aae51e5a3ca53daab8c6a70d461ba427886930c9a50d41f380d6aadf0f8494c556d8c961a4a040c66309ad01fe040800100fd55ae2798542aad3170421555678b46))))) (q (q (q (ReplayFast.packedGroup 6 0x32f21e5c53d07fe0fe46298d93006e51121e0c53d108d0df62c5855f0ae60f2c1be86150a4214ec1e085350a562f0a1e0cc8d031e37441e0880d8a761d243a8912b1016139c28f8d93095612742488cbd1b924b4c6dc43c1807a39341e08d5905da0b6c65e8d25023a0b241a48d0704ca085a290c37d0c2a162c64683cb031e14fc29d85211b26139c3e087bd0f761d4c40487d308ce03dc6298ad707fe37446e48635893a147a290c58b06fa1854646803d0796063c1fd8c5301ee14fc23387d90e2e1c7cacd800901710df61e5858b0ae614fc29084650f9e1f5c895881f09ce0df46c983f91b9219dc2d9437d8a7e11943ea8809031e20341be863505d20bb463681c118b52b5e72683c11ab20bb40e08cbc8a4314842c585088a430f2c0c7858b0a7e14ec23285350faa202440685211ba1203629d837d0a423212284c53f2b4d0f2e2c5855f0ae6156c1e58c8d0c2a142400b80510096064462d8c2318fa0bb48e895490e921d2c895911709ce16cc63a867709823202284cc8d0c2a14fc29d85090c6a445423287cf0fb244ac897875309ce342caa48c7518f2308c9e49539082e18745ef46358c6a308c01b950b0e921d2c895911709ce16cc63a867707f23202284c2ed0a12316a31ac3fb07fe31d4640859709ce19dc89591788a130b6c0a3811d18cd0f2e2c5857306fa14fc1e587510e961f5c88b846701ee314c11e82391a7a337c33c910487970df42c583c105da0b6c65e83d91a490f0601e915686fb14fc30a827308ca1f4441285da817f07641de83c119120f2c2b9858b017e37641be9195195a0b6c65c8d2107b30144884437d8b163764139853f0e921d443a6912b0fae44e423380f7189e012c88a858b1bb215cc29f853d07f6363c1ec85510bb902fe01e8dd904e614fc29e818f06fa373c28487490ea244ac38e80bf0ca6002462783db0096363c2abc3fb2229142601e8cad0aae32e40e08d5486fb063c01e82730a7e14ec31a85211b4e203438f875318ba155c6818d5506fa471a1e5cc890b1637642b9853b078a0f2c284818f0a6a373c290880d0ea60aaa284cc89007a37641398509085a369c64d8cad028632e2284cc890a7e14ec6e7844715f636d42848a69082e29b2284c197220632e21e0c1d90b1637642b9853f0a76013c1e0843b0862373c6d38d0b0f921f1489788090fa2208c2908467228a063c07882672286340a1e0d22503b2013c2c58dd90a7e14ec06a808f0142369c2db84150f8a1f446ee846685ef0ff494441d9878207641de855d0ae6163c3638d4505d20bdc638843f0dca489413180d319da03c4082880f186e544466642f78d8e35146ba8c190abe156c29f853b1c9a1d243a8912b225e1f5c3fe84e71022119c6b08d6501ee10cc17b8c371ada0ff45de8bc309921422372c53f0a7a2b6c56586e515ad561e30a8d7485ef14f433b84e5094a122c65182f71ad10f060ec83c11ae94dfe0c78ddd81e2034a1e0c1d907820ef26a4c491095635a49698ca2878335c429d853d078235b433b849d09ca11c66a487f8878335c429d853d078235a4310849108e21f7c6a4c8070a390f066b88d491bba0f04ac34561a632139a1e0c55f0a7e14f41e084e71ac21304668847c8783157c1e08d7926fe31c429f853b0f7a1eec40487d30a3e119c0cb85611945561e29d916909823584abfc4e72b461ef29bfc437260745a42768bbe9bbb35246b28ddd18e2110c40891690f8a1304980c7b909ce35826eecd651a9215742b98ddd19464c048908ceca6034d4c90a8726a2430bb4020853f0a76026420793150f9537766b2855f0aba14fc29d811f25a6120c6b0921509ce4d4c3dd8ced0f8e375604c840e9a93157c6b883c11af2157429f853b0956328c8ec92d31ac2139c3dd87d30f8e119c2b08d65242a20442078c7101324d4c67645618abe4b4c6b084e70f821d4c8ec811f1832158c2b0850d1a9210dc20f8c7101ee393461b8d4500922cdc0da91029a9303c408f8cf118e233de07b9277186d33c6050804d01a1326621b87f7814203421e0c53f0c2a2bec2328d690f9e1f54895880909ce18646b084ab093a328c9698d6c83b30ef42af857303b2352464c83c100861fdc2538dbd07761eac66c87db19251fde2af85731ba232d43fb8dbd0f9e1f446e0912b0f5a139c1dd8d8b092a4b4c6d843c19932157c2b98ce30782201466cc7ab0f5a44ac3e884e70fee37446dc8d93094e3724260847d19af14fc29e91690882334620b8bfc8fef14fcacf43c18a7a128433b87f7078132662ae853f0a764edc3d5912b0ef244bc2738dd50816204420780030012023c04c8c9918ea33c412e880f04f2449c6684c998ae6338c6de855d19b2326463e8cf704ba203c13c912719ad33666408cfb04ba203c13c912719b132662af855d25a6130423e921504be20bc64c4dd58a7637546c593b7094e56aa6eac5731b7a377489093031baa01146718c7d086e14ec02293b72b0e338c3d880f11b6220242539300a60714ec6e08c81276e561c25384370f6203c440493018a3e063c0694dd588da15cc6de855f0a7e375426088450f6a1eb43a987d108ce03c49808437264e4742980cd4123970bb4aa451698a7a2faa890c5731b7a157c6cf804519c6366c969882f195537762b98dbd0a7e14f4057803f19c620143d887ad1012) (ReplayFast.packedGroup 6 0x1f143dc92cf2226314c1fc92e31b251ffe091843b086211ec6e48dab08f2341c29f853b081a16d43ebc53f0a7614f49a9921f242a44cc3eacc0109da2f32267c47b1b92048c05f853f0a7614f42678c8d009e10c48898dab07f2364c27387bb0f8e103423c85b51a0e203c66f921f04f25102267c0bf08f637249678c5302460ef429f80f708ce1f3c895912f09ce20446c98dab07f210b48898dd100a212ac65e447b824602fc1de853f08f61f5424e8dd1087610b46468dab10221f143dc87d109ce119c2678d928fab048c23d80bf077a14fc29d83c10fea1fe4895912f0fa6201c27384671b2603c42678c8d009e10c421d8dab1ba211e428f8d070ac3063c8a144cf81ee4c74629447b887a10e421780bf077a14fc23d849d190a368c40887c50f721f4427384671b1603dc98e8c4a88f702fc1de853f07821fd43fc912b225e1f4c40384e708ce0f2c40880f71b024c7461f43cb8a761474642412382460f2c05f804b22590f2e09183cb1bda048c1e5847b099e158491583bd0a7614f43eb8beb0faa2fca3ebc53f0a760f845f28be70fab14a465a84a51b8115861de853f0a7a48ac2b08beb2ae62f922b0c49d095632c2290c5c10ae1133e23d80bf080e0f3223dc0bf077a4c0c896922b1bf637b4967803107f2148426784ab08f5148662d8c2318ea15848e544e58fa61eea23dcded017e4b3c896803124560fe426783bd0a7e0bb427284e708f6472c07b87510fae119a272c7c10ea63934aa48c331895133e29e8c27194e03dca22447b879a0fe461d441581ee119a1e5c123017e0ef41e58dd1082a372498184ab225a014465e4415877a14f41e58dd1093a19dc2728123017e1ffc3a9912d006201442678cbc8797048c05f83bd0a7a482c65e83cb1b9219dc25284e50ffe1d4c8968031099d0f2e1e69153259e0f2c64680f718a5048e1de85770a7614f409184150a4200fc6de859b19c620146e48dab1b721eac23d912b1ba2139c2818d9309822fca290c123082a0ef42bb8521008a338a290cc8d0aee36e46de8dc908f6374498184ad0a4111ee2bb8dbd0a76146425383bb22d2336423d8bec8dcb102c6dc8dd11982140c2b591d9105a32f22cdc03f1022459440244358c361bd220ac0bf077a14fc29e86e5082a119c23280f10c1a17bca3785b50ad6170491280d3086a02d48e08a73164e29da21ac5771b7a14fc29d8c79081a1f1489787b90f56139c8aa8d4b077510562bb8dbd0a7e14ec3e787d1225644bc3d684e7100a21148aa83bb0062000c01f84a7092a103c20a85ef0b3610d43ea8c7c886b028421a47d59a8231d4611856719021d561fe92fe8b3731e46d18d4d1b3510562b585c11b3636046cf92d31955048e6bc8123082a31c42cd87cf2256139c6b083b30faa20243ec8753183202fc1de853b0dca39341328d4519da083c2e187610d8e186c35e8d710dea168c28e85710922562c6b4459b817e14fc372826519da1d84306846488f314fc29d8dd4882b02fc29f853b08f216d42b285bd0b82170c6b28ced013210543e287b909ce358491280d3294646dc1fb84e989da4ab223cc53f0a7614f42f7922501a64ab490b84ed0a5230042e785fd236d11ce91282a101a5048e60c8d79077a02fc0918c3708e64ee4aa492c705d20bb468a8d45194604743aa8c7104ca33b43b083490c364e52239c037077a14f43a4912b09ce35842398d6d08f235a42608bc088f31d4438a87490fb614ec29e8621192611e42488499001635c4651807b01ee166c63844738e96445c3a887fd077a15dc29e867709d216bc0b485991a5e08dc66641239af20ef42bb81231ada19dc239874b222e16bc2cc8c6c88e70ef46bc81231ada19dc2398d2f0d363c3a636c239199911ce0ec8ca30cee15dc11d8ccd0b3216bc40f87fd078212742458d711ad233741be8c7083b315dc252804105da0f0498a87fe82470ef42398d692596328c0ec87492256139c0918d6088e70ef429d853d0c4211cc6518c6d1ac2139c3de87e108f2043493b44738aee11ca636c067077a188405f853b0a7a01240468c6d08f204346444c6d8fca1d4c6364c898092019c04683b31832045c68a8211256e04fc1d9820124d607c426482a126b1048e0338c1925fe13042b38d3708fa47440c2801702460234104939298db0df40828c7086fb15dc01e936b047a34ba0ecc041099d02fe0ec8573077a02fc60e837c98cf14fc68584650fa21f1260ec6150a7e11943e887d7104a207c3e14afb8cc61a4a56bc43b0a85211e2738d86903b0ffc88a480d8f761f8e3e9846486fb162c1be855f0ae620746e4880d0fc5207633b88470ffe1fec3a9881d1ab632f457d8ad718a52bee01b92c726d616bc6928d3d0b32021c17e8cde95af08e42d7859919bd1f8e2c5853f0a762b5c3f18cbd248610ec6e884ab17a64d5c5e44ad78b160f146ee83ca8fc7013c921843b1ba22b5c629853d220605046dc811d09221f8c6924ad7820a446c4b9480d8b1630741be855f0ae6063c56b8dc915f637444068d5b197a06f40d481b31ab20ba4aa48c53020a0ffca6f4afb809e10ec0df9115197a0ffc1fc82ed18a6364c2b0954895af063c42387f50ffe1fe48958753100e139c6c986351ba210ec0df8cbd24860bb41fd954918a518d629d8634908f0f0424e848b094a37446dc852199ba)) (q (ReplayFast.packedGroup 6 0x147e29e853f09e62f2a1edc3c1000602fc1de853f0a7a0f6c20b851f0c32300c279847b17f918661e080031b9e0f6c20b853d0a3e14fc9598ba909b60ef45fe853d0a7e12ac50885618652147228fc3db082e0f0400180bf077a14fc276847b1791147637181d303ae1b646ca44e786524fe21edc3c107b613b400180bf077a14ec23d8bd2899f039422f447b9b9e129c2558d75197210560289112881b562c23e43db8a7a14ec9598bb309b6000c1ed8c11180e14ec29e86e303ae1b649128a19151204c419491490d0d0f6e29d853d07b50f0629983c087b713cc5ec43c1800602fc1de84150782140c23d853f0a7a363c6da840d07fe35d42c1849519c6324c00083da881b36d423d8d8f0a7e14f42018c4f081a017464983dba6720f6a23dc3f907fa313c6ba8db50072160c67143c1882a0f041de853b0a7a07642798c1108f319045af4415878214ec29e8bd90a060f0405f83cd00060ef429e8db51aea12545e843cb8a7614f45ec43c1800602fc1e5852907821054214801509da0f446ba44158782000c20a43c18a520f2c2a083c1015214cc21443c18a520f2c1de853f0a760f0426284790856108c5ff8015014a14d42569103182e07c223cc3c1098211e40f786f308bd11e61e084c5079607c40528533275d11c62768bc2878314a400183bd078214ec2768bd2882b10b46ba440f803200ac0a0440da41636d424c8cb8879714a429985c50b9202fc1e584ed07990f2e00183bd0a76306c6ba86f509862fb41e0c4951b690df6033897282471854633406b8fa21192001c3bd000615dc60e4003877a15dc09183cb000635e46de8dc906fa129c25684951ba232f46dc83c10982364c273912b00d61eac6d58805007e1b921e0c11f08fe140c66e844486fb15dc6bc8dbd1b920eec3d5912b0fb6139c6498d931b7213040ec852719ad076629d853d180d000e0918003087e0f2c0ec837d1ae210dc6b283bd0a7e14ec1e0840f0b6a15ac2068d4926021f12207c3cb02460764001837d077a10fc6b883c1092235a42558ca3023e10dc6b2853f0fae33b423c87c50f721f4427384671ac203c46a484c10c6e11fc911927316cd0f0609183cb000607641be8437087e0ef41e08d711aca14ec3eb8ced08f2568c3e443c1886e35942bb853f0a7616d42b585c3081a33b43e487c50fc21ee464984e71ad23584969912119450df621b843f077a15dc29d837d07761ec440483c10a3a368a1e0c53f077a15dc1be83bb0f6220243d5912f0a76103423c85b50fae147467f437d8aee129c25684951b4632d46d8806b09ce362c96985670ad61d543eb8c4b19fe21148b2847880d714fc29d8dca800707641e58123077a15dc29f853b00d6110c238837d082a0f0427387bb22561f1c3d58805000600fc2078c78882b0ef42bb8495082a13041de8577092a105425684cf0b3611ec62d44cf877a12b4655847b823e14b423f441598fa166c6cd437d98e2359440887cb0f8a1d4c3e8841506fa30da238c123079601ac22185290e4d0f0663a859b1b0101ae0ec83cb02460ef42bb853b086601ac23883bb0f561ec4895880909ce0f0428e8d8a87830ef42bb83bb0f561f6c64987ad0fa210cc23d851f078236c223dc3bd0aee0eec3d888090c3111c61de81230796076403584330a7e14f46388d7108f635842388c37082a1f3c3ed8c931ad21304668872688f714ecabf4471878235a464987e50ea60df21e0c3fd0a7614f42608d37082e301a035c433078235c42488d690956328c08f8c710a7e14f423884670f9e44ac2738d6109824b4c23f8567082e1d544cc8209021601ac1fb4471823e33da1e0c5770a7e129c2568c85196a00fc40287ab0f5a44ac3e884e70a3e119c6c5804900ce03c464b41d98796048c1de81d9078210cc238847b1ada129c6e0447b8aee36f424e8d70878315dc221847b1b7a31c46b288110f921f143fd87d107821054252848b186e328c6b480490a6a440a0ecc577087e10dc2b08dbd1ae21274267804d03b2328a2b0c5770a7e14ec6b68d9f1b82129c39383bb242a1eac897840f08f2023c72f8cfa899f15dc29f8dbd078235946b887f50ff244bc3e9880708f2119c31a8ced01e21582238c3cb02460ef42bb843308e235b41dd87b110123782238c12308660f2c1de85770a7636f41e084711ae111ee6b68c810b36367a1e5c123017e11ec267843d087210bc1e58c811b3e20443e287b90fa21054623931d108d0f2e05f83bd07961ef43e7912b225e1f7c4088c8509561f723efd2cf0a7a368c61f84ab25c632ac6c0805122c11ef605f83cb259e0ef428f84ab0f7a1f143dc87dd082a309c028911307f2139c61d47dda59e14f46118c5b25c601448b08c748f7b4b3c29f853b0f7a31e46118c5b081e11e4028808f18c6444c1fc8c7509ce1e8c3ab87c104f2525c62f451f990a105462543cb817e0ef4967851f19261f743ef87d10f8e201c1e587bd882a204461f451f8a7a147c63e882d18ea139c3de88090795147e967853d0a3e20446cd8c3f082a1f3c89592e3105a360228fd2cf0f921f1440487d1082a310c62592cf0a76147c0c78197184e014488144158a7e1052267c7ff191a133c23d8dc9017e0ef429f853d259e314c07b84670f9e44ac3ed92e31926364c6dc882d87f255923ffc47b1b9202fc29e804f0ffe) (q (ReplayFast.packedGroup 6 0xaa43fa87f926da00f41568ca10022344c9ad82ed075e2a5a008c0f307220b643fd8011152d0ab63fc803d26da1fd415480f3071e0e449418d130ff600444548a97055a0b34696823d1ae630d402d87011649004615882a7043e229400847fb87220e4c54682a7151d1fe6154838f071a31bc122822119a6344c675833d1992350a3fac1e30fea1fec6a18c6f19a633ac1338d770dfb1b1c2a343af87220e3c9798d67075e03cc122803d26da044caa58c3507260e3410987490dfa087c549823d1a5a0c744d742a9855208843fd8ca1071e2a6416c8d7e85531fe4079838f07220e4c3ff8a91115a087c400936d007a4a0c54c8d1305521bf43a49363042d20061c787ff18de091468988011a860b4c54c4801871e0e3466447ff871e0e343fa87fb1a86332463747f9871e0e4455487fb048a08843fc8d128ff702bc1398d47199635da3fcc391071e2aa43fa8d43071a2c441c082db037a35ec63786c304e635da3fac27104c635dc6658cea8fcb160492a82aa8fc30e3c1c882c28fbf0e544d947dd820a25ca3ebd13724ed1f5692f8c5c8fa7024c37e47cf81ee503a3e5cb6310891f26a8c93b68f7b16146208d628f7303f4827903f092a1264812920b1e5d1b963728f23092a3c72372c4ad092e4012371c431009e033a36cc57b2772494c58c45619b1a085a29fc51b16c9147e28d91b91002214a0ebc37b23a5074e40187ec81030e4c30386f48007158429e853b010214fc3ea85610102000c31e86e30a7e074c0eb86d90a7a147c29392b30dca13b42798bfd1752300c508832908424e9c53f46e58a7e020428f852725662e4c91280810a7e1ef437287b914d11ef6040853f13ed1ee62b087bd09de000c040863d0dc614fc0e981d70db21ee45e747bd810214fc29e8bca8a3f4894294851f25660204001863d0dc614fc0e981d70db21ef23e2c4ed23a11ef65398a0317ca2e6c3dc8be88a3f158404084ef0a3d1ee619484208dcb020429f8bc88ac31c9c2a180810a7e14ec2b041898a5205220c2c189030914760238c56884304c42719450879708f4204412387f2142205fc51d0ae2108428a4081817e048c2a481df03c2484c040853b17a64d5c5df412389da020429d8bd326ae4c0a05fc0810a7614f460380bf0103048c91286e502460f2c3dc87bd024614ec29e80808f7b4acc29d81d70db214f43de935716be2ecca348a188f7b075c36c853d16922e7ca348a068f7314ec29e84db09c6150c2948a188dcb14ec29e8a8926ae29da316c62d0c5e43fa23cc18b03b2120423c46af831611e6359835c8797048c29d853d079611e42a180818a5202020d3c323034d11e629d853d09e61ee460843cb824611e41e5452183c6151a23cd3570a7a2f021e5c3cb024714ec09181e10a4211e42a484ed09de2f822cdc6c10c39139e2c4861c88f3048c0f0854909b613b429080030c7a1b8c29d81d303ae1b644fe84e728a204c45368e5b08f1148609181e1082f14a42a341238a42000c20b9357024613b427793a709b618f437181d303ae1b64acc940914ce51e44fa45218246105c9ab84ed09de2f1a284c58d0799105e09184ed0246136c29d84ef17c227f420b84e7864e2cfa20bc53b17c2000c31e86e303a6075c36c9451026229b472d8bc2835b06b40a041238006048c28486ef082e18bca0884d4882f1bbc9b28601000650d41f08453082e1634889801923dd105e2fe80030a76139c9ae8589082e1b94ac38bde8a13048c29d845f07c2150c2998bc289cf14ec48744179af237242518489197a47646dc41ed876a162429041238246117420b845f07c2139c22f83eb07c211742108417076a000c3e289050ae21ef431581ed09a9139e001858d0b1218742cd85091ada35d430a85430a0627fc273943a8a13000c2c685890b36142430a85431b8a140c2448db48b3735e46e48489093636e42818dd082471abc2cd81230f8b140c2a1459b80061abc31786ef26ca180430287c50ae1048e001858d0b361b946b281231ae91b963728d0b1b4e18546ae46e5a25e1eac9db459b800616242c685731b5635e46e484a30936166c65e8dd119ba3232357c6ef0dca1aba3e2d4110dde456c9ab89048f7b147437a845d0cce10842b847b9a6ae2fd205fd35722d1000e00180bf0e4f14a42a14185830a00ba372c6eb08a64b0426a46af89a613440f586ef08bd18d610091a089cf15243319484800702fc29d853d0006150c040c53317e5000e29d853f09ce000c05f808107c2150c2b0c53317cd02068d1853f0a7615240ef81e1040a135c04086ef08be2ffc5d58c0514262a0409884e30ac1139e29d8bc3017e11ee299854288f314ec5e143c188b2116c37781eb09b10ef664d919483b3062c91d40bf87821aac0ec84f3017e0f2a0ecc0bf077a14ec29e847b182211e40ec447b87821aaa05fc3bd017e000c27684e70c6a14cc23d46ab8a52535ca16463589da139c05f8003077a14ecad4847a89cf13b429d84e717a6149c5df451d8d561abc2b844e78006136c27684ef2566139a1edc5fd08b90f061e083db0a3a13b431a44e797ae1b8c0e986d913f2139c5ca4635817e000c1de847b177d18662c2849105d2358a28ec53d0a3a2f4428e83c1000602fc23d83bc8a3b0f0495983db09b6000c1de853d09e62e7c8b48bf5140e0ca428e84ab1b9d) (ReplayFast.packedGroup 6 0x68425388cb1002319c88949158e6a1e3c39c87871182242c4638173031e00ac00c887f027e245418a8333118a0534153891994260be248ac211041a32d446288c106320a9c0978f1492170844107837b23d9204e0c58812920f04c409a8a4091f70af41b048f78b0e5442476c4c11a2d239e1ae8359119b172c90f48b5803647f244fc68b0de9222e2a892ec910f12a424b904090db16642bd85ae90cf19842d44853a3f6278463c8c80907312842459094904f127424d84872135204e108820f0d660d823cdd381072d071666181c4804707f48f293908037006c0114795a09a099c7e0446198ae382a1dbd0e9135d0a6ea838e3480370a6c00d43b58cca07621d9d51319510ec637586cc853713cc65141d989e61a6206cc6650d2900b6320832529b900a601c8c8c80370ecc1db801b004613b4664402391f6241a00dc8fb244a0a6c06c8915113e246401680230052006c44581410262249206cc8fb03b2489444f81750536246c413890b076200b4011802900360ecc1da8461298e116c466886d01b20e2c0fb888b029e4e3a14dc91921e6076614d83b5076e23b40ec891c8ef71ba4366429b904e0a6a2f9c1fd29ed0a6e66b922511f60a6c95985f311ed0f0637c83c08be70ec437c8887005a008c014801b1232227c445851b06d20f06194952a8537489447d8cd702ee1a841d885190782248444f8c71122a0a6c46688b506de090c3ca83468537489447d889f10ce0a6c37c836910da068c45a43c191f6246447d9225113e335c1d88cd910ce1bdc28c88fb02ee1a8429d8387005a008c014801b07660ed41db85f3119a204c3cd885312361dec1e0888b11ce24540fa883890271bdc1d983b70be6204c32b865918de246a66cc3690a3223ec01680230052006c90887a50e7647e4098888a99af247447dc533242e23ea492c3b3076a0edc7b1844d1eb50ec6492853307620ed449284430052006c666d22524820332496d2a5228e4ea2486c3a11e91242e29e853b12591e4ea2b8792910f2434666888709be242a666c4db1945243666684db19462432669c337236933469839558999b136c1d983b71993504426946978cca1a5a660cfc704ca3ae20d1c0b5034532f65f48eca997309cc7584cb58cca0c32658c03d012a493a656c2e905ce3df2655cfef05b6413a653c1e10a91328e1d883b308012da601b858116d132869b393b4992f06f406642b18cca0ac2649d1a3054517ce2fa85f3119a118448a4c8da7aa01f2644c4f9082532162ce94e099033df424b90c498fb1a5463ac6e90d9523de63a924111ed31d643382a3005a008c01483b100360ed447a85eb088a008c00d802d005223d463a8539019931d6011801b005a00a447a85eb18e931e626d954098eb0ec41da844098e30ecc1da8c4e904f14a44134867852e219a399ca990e6531be3bd88e698db080c1bf83a690cf0a5443349039bce37aa413c3b5076e209a433c29910cd23ee72d80290762006c1da80cd0885219e433846111f6118c4814c6789e611ea230c60907660ed4076846098bf431c24b8f7e98b7430484e849521a9315e249848f1c05314e1948682989f17f422c4c4b852a0972623c29904b9310e79e8f4309f23cfa620cdc7229e04940a44c3f8c6e11f261dc4f115f52ad62c485ee8a171bd42858ab4986f1aec37a4c359e6640a424b90429867168c33792fc8a5b14b42154c278bfa4e82611c5bd0b7e1bd260ed4b128b5306e18194249357291c4d5813713a930660df92ae82532d94094914c982f14b40a44c1189462c4a5e8c15517a1303e3178482980f1bbc34c4c058c9619342b84c038e9615449a64c01a7be435a553caa717ff2ffc79c84a11e912ffe25184a520d12ff67ac849d1ea52fb65f68f7b09423e1a5f6c4a3095a436a5f4c7fb1dc612547784be18b960d725ecc03f10092f5e10780670766011c6074b63807e2d8a5e8c66309a92f3e7aa84a521552f3621b8d4e9797010c40240e181ca03842134bb3807e2eae2bc8599278d27ae50889ea82df13840a7816f285d2ea62fe94ca832344540c883cc972713bc9564b658cde51225aacb5527692d7e2cc9382964f169c11b916d04692c468e685ae8a0f1724283842895fb02ac2e6825c956b562c24145178a2e1d42554c50309052a6616d82e905da3c5a399c73305b20b9c7fc47339e920b4c791453f88de1b7429f45dd829a1ccca19426b84d6177488691ba95230c749344a8f87220e343ef4a8d894e4efa165c63905952a260ad866f04560c4a540d137028929b62478a6c94ff082405091b70de61814a0f92ac94db161c9df44558092115250cc4f32345284e36d83449423082c9378a0483970604911853122e207240e5843719e127f612c89f78146529a4d9c6650d310ef62c083bc935f392ca904999a9b21dea487c3ff149123d647b88f5005d222e4458889005d22b64569487141922b61928329139922a60fe8afc914b19bc27a48478b8210a2416c9e916da0c64595481184c63a6a403c4432ad211223efc7df1569200678c8fff05b23d623ffc5870af640a23fdc48909423baa05bc03d04361c6c05b43bd807a09cc1de47f98ff21fec5fa84df14191fee26e84e3140d1fe65028beb09c22fc23fac20f2abd0ebe1398aca85630cd434c42ad8cca0c3a154ce911faa099476840118722)))) (q (q (ReplayFast.packedGroup 6 0x774abd486f829210aa434c86911812196438886b10d221dc2f5814710de037c00182110ac6009c107801924f2489423d926f10ca216442b81f303ba04c4abd886302e621cc88980cd112521ce26d81470716319c276887910e60ca48304869911a21ac434853308f649bc63388572566136c27681f310f221c44328c5310e522362318913121214cc23d926f18ce223495984db09da07cc495892711f2314c4944ccd8c1a2342664c14d029e16c2037c06f273d32a648f81c681d703ac0174ca38d8a18bca0e91d289a313449408667058d3236039802e99031bbc34a4c7185be0852637c1350646137c0a79431072d16ce0288cce8b634fac642454b8b66152c2d84c6d806a33d22cfc59f2acd30168988cae8037006c60244558036115228ec01b0a3902fe00d80be830b006c0c24c578036461a59bc01b24d52c9e00d95709533006cabb4a8d803648f2528c01b2b2d284e00d94cc8107006c041417b803605ea118c01b0461278600d935c924b006c95b4921803645aa301c01b0c05247e00d8b36923b006c901491b803647a248cc01b234d073e00d81ce81af006c06b490b803644020acc01b02b100be00d802e8ae3006c2b849018f421e743c3878f123123fe13382731cfd23f67c582651d0d2216442844491f7144c40348f183d21bd2477c1ff073d20e624e883891d701c459348af8df222ba450c287114123a60c188fa91c7160c54648cf8af64caa371c0a10dc5232e32f956c917b5024a8b48bbaa2a133a45cc39514a122be1949110834f07f40d348a18b8e52b244cc5eb2691225e0fc948e910b1124297842a90fb15fc2ea46d7828e236412188a28bbb05dc8f34369a44a0da41088895041e47b444b8899081e1b5c2ee81468daf084410788cf1f691776121888e86d31774108820f23da051c13c802700321b5c43e885b06d2033476282a30bd621aa43ec87d248222ca43ed24129821b5c108820f23da158c2b6887d11d222143be8ec490fb083caa181470ac615b4121836f0efa3f4236bc395053a1774108820f23da051c013801910b6218c06688ca8bbb051c1c5856f0422158c013856d0ad2006407880db03ee226436b8395236a22bc0b980cd1172228419b88a7114622fc43e82a71a22177245cc8cb028d22be44c80f10422083c8f6802b004e006406688ab016a3a8409f88d905b239aa36bc89901e2084410791ed004e006447180cd0dae22ac4758ec48daf22ec457889911e205d429d814703ee036c108820f23da0e2c45c870b03b622f43ce87730f2e229caac839722ce1b5c17988489173084410688fd114e2d9445c48bb91c622ec47748fd829a21ea477c211041e47b4477925111d717ac47548bb915e23c447188bb24a217ac45948f181e2009c00c80cd11e122e645c814f10f523c60fb814701b6083c05a95430ec522f60a380db07160844106870b03b61e743b99559072e1b5c37c831504fe32d445e88f091c7051c07888d0915f03c4108820f23da23a40a380270032033445788cb8486232a46ac54703be0c4a44cc211041e47b444c48d3828e234613c82a2919f0b6478648cb8422083c1b78fb51d1e02d443288a110c20a9c42f48c98542247a463c8e311e22316108820d066a32d23e3c7c71b8522f612188bc91830a7c46f48a184220834198830b03be0e9a44cc899114222ac1bb889691430dac1b6888e9133228c46c836f1129224e013856d0a5b111429684488feb55ec1c0436990ca218c1b48858828f051c14b87f4910b22144478369115522161b38375112d1e16207856f0056474444c88fd110a23fc3c2890090bb07fca7b481596ca13d23fac147102a396c42e82950032009c06687f50ade0844015820d041e14cc937847b18ce07740ef81e109da49348e88189100e0ffc43fc339047d21763fa8299121221a42318910902b051c14b886b028e205414c891e902b051c3fa846312251fd607686090fe91e16098937a828f232c0a3924105461e1440a8563003217ac88993488f0b21743c28147119214cc6338543119e235443f84ed06521a0c468485d89b611ea40ac019004e33323c2c147119207f443f477d854217ba0e5c6a70d99051e45088c103962484462887f10ba2354190891b028e242c46382a728661e141bf877d112604bc9af41cb9242231443f885d11aa0c8448d890b118e084410788c1054e3fac7da881504ca234c75083a5053a009c00c81cb0199217649088c512360844013820d00320cdc14e885d123a4d2c44980cd016a3a0c75382f31d41247614e83371242231448588c711820a9c48e4921866221fc108820d16ca23440a7891b1216231c015820f003232d446a84e118da224c09f88c1114205cc097832723d60994785491d9142051c1088027041e006448e82e1124a24843618c6d1f7203341328ea4924b22841088027041e099c1398f091d1631b45b349218422009c1078f211f6e099497d8ea2923b08441078ff51f661b0c1338ff2828f051c48dc90b118e23041b588a0828f23040a388930c7a0dfc6368fa511a6205648588c7066e0cc446a887f118a0a9c94388152865051e460887f028e23540c7802b00320c9c097813f122a08441d08a98922b084416d8f14828f23040a3812f10fd051e4678019031e00ac31e81471182242c46381730422158c43f891503ea) (q (ReplayFast.packedGroup 6 0x325e3748694899706ec0d881f08613132c184815c90d344ac89788690ab11396272846898c70b8496f4c53a03e0bb47924c398b2e2bea5bdd3c30cee23143d64b1b9532246257dc579278d254e2bc8d0d17b124ce1768ec69263016c2cc9328925f0474017492b820e03fc0f84929925224ac49b8137126524ae0988135128924a649f896b025e2532493c57b0b023bd2492c0d70d91248e4aa8953063e257a242c01f0909245e090815c922b16146ad491399360aaa484c03d187223d2482cb3113a60c7458d48f98b86513a47ac03d017523ce13985b70fc92396176908091bf18e416348dd91ba3b641328fd891bb099c1398e9291b71724215426b8b7209aa46cc27111af09bc77748d3830e231e0c1802e918b445c2a548c1863a0ca45bd48bf924a042a45bd1dd0b861112456c28315f918060f3918d21f2180422f46dd80721b72383cf471c8a41b498887070e96233a455c10903e1229e348855b0c9d228e0d481f0912b22544518f75094e3d3a451c48f09223d6244acf6f1f01224e354837b0d99223627192389107109c21285c90a25220633184f10d3108562c0821490f704c4271948890f307e41b99579112d21de899897090eb083435a85e523ae15c2438c4ef15f521ae8e38afd0b9a02ac107804f086245bc9d993d10bbe038495c818b040243ec94c44118aa21042434c5550aa6104400483dc816f065413780b690cb00f466d48638e96445c9c246298c520aea430c037266d217e2b3864e902709cca7a43cf806e0f3a12fc02504bd1f2e1338cf28f2f12dc3b9933925991e162c382e126651dce25b913a8dbb03dc3e546d78b0a0b6ca8d464785d209c410a874f0e9a20ac89c86470aaa46b22fac015004a05122f4c65d062e0a9ca71839a8bc722b45d289e9064e2caa2b6c56b0abe17ba2b4c01325b114ee1c786a90b3d134e88a83cd0026156c1f944d181ba495a1bfd5251f120994741430b9df209947f442f58bc617a42b841778bca17b454c41558372450a015c4d102aa134a00cc02b10be00ac3c2814707160da41088027041a083c00c80db114614ec46d837b06fe1b5c46c8895019a05cc0fb80b502ee3a2c63183a103b63a340a582f50616235a29dc3690042009c2b68569072a14ec37d86f911be23842fe922524fa0e044348813085114ee1ca88a306d20d8c108820f244a22541c0957b02e207748d281a282ef051c121836906c61dcc3cb827f0dba491a015d22506d200ac14f83810ada009c3c28813041e0844abd81e722be17f42f5886480570da4469837f06d20e840158177111a009c00c80cd06f6218429d85f511552186108820f1fea330445382a7115514ee29d81470422090c45382a7081e3fd442dc2ed1e291c6635394028adf1c6462e402b85e205dc015888d028e09e41b4856f0422158c2b6820d0ad2083c15188c5074222fc29d830d0616090c37481e506c2231a0bbc02b02ee1e141b48363028e15bc1088563004e15b41068569041e006418a885b05e232d4186830b12621ba40f28361118e22fc2ee8861125e563c87380cc90b700ac1b4885b06320c8c472886306f6231a431c85b0632229c4468369028e0844107824310c221649ee82d105ca3c2242dc88d10b6051c43d824305c6216242dc14704f20a8c42d836890c30b8c446885904ca223410882cd1d4900ae01582e300560c54193887b111a051c42c824310c20c6c193888090c30844106820f061a0c2c374947b1105216e1bd888290b3084410782cd1f7100ae0a3827906d222cc0154857a7721d243a587918ef2445c59282f1268500ae015864110ae22da015c88d028e09e41088ff505b23cdc151802b00321e4409f4857911a051c13c83690422009c107801905460e8442b8ff519820b6406681bd1e6d215e0a3836904f20a8c1d085f48f230dfc1b445f5911a14ec1b48211004e006413282db05da3a7c64b89148a7708441078fb305b63f1a0bbc36906c6051c1c58211041a083c43b85f5118221c443c86f710ae21d429d885910c20c3418586510dd207941b088630d4205dc42d8791248d216642b887510ee21c443c86f7028e17d41b4836304f219646c4886306f60a8a42bc8c110e221e440988630f0a0844106885711260c9c4308859061a1ba4873886a90e32304462886110e2204c4318893854e051c108820f10ae0c647d9824310b521c646088dd118a2184446856f0056158c106801910ae0c6444984f1047e12144388145259e26ba449c8c10042083400c889291bb223434d485990b22234015801910ae04fc09789151e6d23061b4814704f222ce1d082a29127023411f488d86d222340a382790d8a556a446c78506d21b0c8af486988ba11640f0854909e613bc1fa4865885211723c2c86910ca1e1448289130ada009c213856f042200ac01085630ad2006447a91a309e613b448b81451246193c1fb8641111a3c6a3c2c78524f223ca446c44d11191e1672d856f005614cc95985470a860774276878523a20522446c2111ed60b64801487389da11ea432d225072a21a443283690422009c107801907020334abd81dd10e649bc44d4873841e08441ca8369070255ec0ee881306d215bc108802b0ac60064207926f0a8e44b424186c51002245c45986e5026e02d416d8e7c90d30da4108820f10d2237472d838124de) (ReplayFast.packedGroup 6 0x187287dc2ff069607c2764c48b1d9143e635a8d70a07f0f248994d69a07e151a3a1c2e70e85357637886929593357406b4895959222542558d68a1e73ccc16c8ff095534ebc2b58aa89d4353243188121824a048475082c4a14317142145061a7e2428483050e793f22cf40978a6a8b93522cabe45c58b8a1722863c8db27465652862c42d2215092e436857b04952d8e5b18bd8a18334dc97e8605236d42962e585c71a49427684e8afca12b011484a50a1a7e24e6425490dc9ae30e446b845318a62073245bc5650aba15ac45b509da532177a84dd09f1ef212b486c5095807a010473650818dd21a4a83fc48f218941b6375845ea0c342ac25590a4a087162461185ee9e3f19a4546430986120b9c1698f1e86133fdc16c8f4480db01b4184487b83ea21ea43ac5ed10e921ae961886a816f0b9c05b402d89ba00b2341c1fd0d0534d60fa8d349477520c1b88a3a9a9312946a447cb8b021f2a81fc04f280d40460a9922c85eb0bd415080188a07140c216855d085200942af84829fdf0224042808b003200ba7b7c5e70bc20a8400c857099a308747b74cb183ee3342210c1f508410eb61d68cb09ea307f48a8468389ba1a0a69ac14f1a69068e1ba81a28783138c1e04c1b8722306a3f2c2730fc9147e1b6851e9b370b9c1748f369a8f126c6cd4bfd9ea2351c5fe4f51a13a428c2558f509b3712846cd4fcb8c623f2a6b4c4931ad2426a7f5c63b283a453a546d47715193f661938bb09fab0c941918a169fa30c8c5004fcd962a0c5c19189da817702ec92f918e9acf18c41ae4261a47e0692041c08304c105660ac84d484c3029c1304ac9a3c6359c8fa8894937f51544df9487159124762f3891d01ae496a6c1c21d01e608346c14d619ac21bd27e5c62f02553ede0269370884b2a646c986b50de902a605484249f6b030c063802e8fe31fc41cf4fb38dd61b3a446c1f511193e9610080cb02153e56256849920bd0e6637c839899b3013c21d8cd89f1719a42d44f89a57212043594f6f81e6475a577cac914662ba443c8aee9ec72bcc45ac64d116906be0d7892a9eb718748af93a298df07f463745778aee24c20c2c1850a213d4e1328e169d2f09bc1318e969e9f405c1378eb099d3332c6744d2b86de28f21b3c36706ea295a673cd2b04c6339a78ed0111c4a54b480d4a3b86ce0dd451d4f198bce178454c8cfb0d6a10d2787c35f0306237c1ad4ec19f9a0994760438387060882784c391121600bc0f8812506253a567e5826f04c63a52771c3fd10cd33a6635826519d13b6601286548eeb037c3ba4d87998645dc8d08d869d9b1be4a824ecba35e1e8c00e83f68cd719ac2d44ec58ae235763358d5c9d7f3ef41328ea89d47162c9784ea1871e07c274dc36900361b2a749c27104ce3f3a748c61d0dd65472745c599224a2c92743c26704e23e2270dc57b126137566ea8e1a9cff3eec133901c9c9b15941fb4e03808a2eaa6f3c26704e63a626eec57b1bb9378613382711c2d377601b93e09bb300dc49848119d8a09bc40848d991b23afa6eac2631c8913967b4844d09c937467cd90332076373e2dd8099089a4de47b44dcb9f8a098c80e4dc99f16098c7d04dc580b652d246bc8d720fd37066f482731c6936f61378eb69b7309c41398ea69b6b09cc8154db18722056ca12916c9b5754a413982671d1932e665c904c9b4f45b44e24d83846634c25bbcb771402276c18f89e69a6317842f380d71ae12dde9b7831d06522dda1a1c243068523066c188c129e627a2460c8c11a61149e22485271ba5368e1a482c50ad64d4a6cfc25506921ac633483128d5b0d8435686b09b37351c7c04d63a2c6358a6cad18b13f9364e54c86929b1f199c37a4d3da40a1a54332823498af030c62b43518b960d42359c6b3280106e60dc8d3c9b1b16642cb8f949b1752c406a4d898bda17943344d13803a344a6c3c06f07ed199e2cf83f50cce24726c0d32522da345a1a8c35104b535feac591d08837106c22e4d7b8d7a35124d5ca47135628526bcceed0cf23bc26bbd57d0c9e156c3384d75a3ae43aa35fc6bf0de935ce2f085e70d7a35c633486f49adb35b42014d2f9a5e3cd26b6c40909e2532a48fd137123d00ae8ae802a9ad312a444a4d67912a12b48f14d658b7e358e35685709ac3496c33585709abb0f9c2d44d5b80363202358c6b10ae130069548c009ab3125c2568eea9aab39b473e84951ce52db675886771d692306460832116d9353e6a784a9095640b26a7d027095a41526a6c4a71e61352e252867921a5352625684ab2139351e25184a5093e429a6a2c59f07e519a633686690ae1350e0c285149a83131c8ff41b5836a46aa69ed32701a20574a5845c98b921bd2697c2d91fe534b65f690a09a4b1a3437a4d218ce21bd268ac5c30ae1344e012815c9a233b4c73684ab1d99343637a83610c7219c21a7c34f014e397a685c6bd0de9341e34786f499db33b4675c16919d533de67b8d07210e19ec83e4d078cf219fc8404d038d4615c267fd2dd10351c1e383901c99f72a6434a4cf7a03e406c33b901699eb1b3437485a901ad239e04f88e704b133ce054865499e302740664ced9c02059471f4ceb82c23d02671ce2529d6405a66fc21d01e618e41828c230ae1336604e94608e0f1c1c8424cd7843a03cc0f8890b21d532d60f381e10391))) (q (ReplayFast.packedGroup 6 0x15b43998c5325ba0b1a093d2250ada061c52181cb10a6271419c89af22ba120c23e812709da474c55388e594762c7c6958a9a90a7072c4728852839714a40e5485391c224dc18a885308fa08dc5b2485381a6355442984ed07d9239647288950d9a1a9ca6c48e58a522392521c0d314862a84597918d06ea2c4c75d4937a2da11f42f189ae91cb238406994d91aaa214c27685e307db291449b828b816a2a7a0c3c8e50a8e48943998c5321ea0ce447292dd06020bfc1c8856d186e3a5c14587330a5253646298339060243d4069801923920af40f381871fde014c784802f07d20a8c02a82790a92314c19c82f10e6643d406984db24160dfc11187590e2a4c0c6aa83ed1c91239662983390e6643d42b681e111ca0ec436686a90592009472f955291cb1ccc2a0852911ca53648a687f89d2f0e4414794270a190a3e14794588517143414582a29b373a5c7604c53a45a366c629530b8b1610221afcd6506bd48b617082df05c63d22202c40504690b7691682dca07b40f481b5307a0aa412433b9050a6072fbc5f88a05173a29d45f586f7029e51a297dc403264a08fa656d2fb11c1239665688e4a60313cc29b52ff81ee531297dcb49139a1a0c59552f3a4d6116a60ad19323fe0a4a5cdcb9b17452eee60a846f18252ede5dd846f176d4bb60f786f308b94b8e1f1860508b14b7e1f18458a5bb0e441808c2291cb23947a052d988ba116c30283f4a5a7378c1768df6a59b44b4668945ca58f25245378a6988c629a2961c4e10cae053c99a84be948b29144d086831479205640a8338a583005ca0a434d86020d3437a40e981d2117a834cf3905da41a295bc659029a5062952c38f0585106e107841b1ba54a0e85d910302b1106e01780e9083505f62d1817c92d71964a5b4937926e25aa935c1e10a8d3c261188f0895932b246b0526994ce2efc28d8bc2a4bf0bc419c4aa782862a9a92dc5c3041e169c9928d651ae1495e0db913ca0eb345c8a69324a0c741d48314b85965e2e141b68a5e91e313048ff435785fe0c041ab88f103e149562298402a197017c3e940eba1961bd2074c0e901d5211e22f80e9108d48065c8837314cd3b669008d3a8cd70fac335450f88fa474476c850e96af39241658b251e01274617382e91eb11fc647089d116b62d5c59789470dee1fc4a174937926e2594341896ca197334430550a781ee544205bc09301e202da2b0c5990ac1424e06b86cc86af07c41ab850c94fb2a144a6846314f941fe260840c987f1a9c61f4bf78b0e16142bd90aa97cf2f9c5fb846313252b263758ac887e313cc27783f09073562c8ea48279072209c83f84a7212541fe413907f2145316e69194d924a920e662d8839214e1224865525586b60d6431b941ca4a7508c46f524da49a5362927c44308a6201a926cd23229d48f637486ef0de23582090c121058d424e2489092983b06ec0d88c1ca31346242ec51f3953e2b8419389b8859754cc8f98f71092a3d5212fc5cb06aa097c1654d59a4e21b2a6aacd551ab254dc769436786ce53fc52e51cf80b616648e7523b8cf648e633f8ef6a45b48b417282d11e2d48b67a482cf1ff1488e02180391c01484e5b98b91063e2f1a905ca9f15c2256456d8abf005a2b625bfcb7f18a108562ed875d0429481696e874ca407005c9ed51fd8bc2179c67d8f199e321b0429051fb942e27ac19289d09f9b005c6bf4d4da44a034a4ebc53313ad2dfe6a68c2a96d72dfc18e8bb08a17130c2854b15962a3f344f3831916d547d68f58702a3df320430e51eb854200642fc85fb1ab506e606980d1003a06e27e8c99f063a288249acfd1126947a657e84429fa34dcc4aa4dd5a8ca26da6a7cde11ba935362dc91cc97332e64a5d8fd111c130166028dfc94cb353c7938d4d1e6d22e605a88b9149626941908a649733534c5cc40a5814a10a28c4d1891009257e4aa895f065224d28f3d57d0d6a167c7b751e58d520e028f1c29915f902a68e48d2301510b5e16b82eb1e2939fe5b38baa911720144458afa95732ae48154dcb9b9609c473f51d78382115a8e7d1cf0b5947362c09255043546ee71b82ed1bfd46e617182cd1c4546be00983f4a35b53d4812503da07219dc81e51a785921cca55dc95915b628a456e8ad9153e2aec0fb851ea34b282c8d0c93d08c6280a8c6ca75016a263a8c5c6c70a85461ea688eb4a2f306fc06943efab1a0fba8b8d423058d45ae21f80d2a2d31ae46bbcd770de9095e12b8292a2cb18542a543118cd20c421f7d41707de4e942d18310a2c71e8c74a51618c1203b4149515b8142236a678ccf106bd455620a84449b7b1bd42cf86709b7319a41864b678072010c6ff4649a1d242ec08d811912562d9a22bcdb91b7a115a321c09f01a9153e324854f0c852db65b68eb8a2a316242b6864e810f416c17682db1e6a021c7f95149813e451e14394aaa263198c34c45c5824a0d7a286d4230591115e75382732039109e2e284270a1a115c0f8512593c21162463c35b06ba094c4634d479a8e2ff2890c26f1de9435e776827321ad42a6a81908491b33b3c13990a891af235c13988d88a4f149c222505f8926417a88dc57b0b324c2a888d111219e12347c25111891612947b84b9b92f6118c5cd510d8b0a4382408d5431021373e7868efd1e76373c79e5105826e04d44d451019752) (q (ReplayFast.packedGroup 6 0x11fc558480189b61ccc47080af009e03546c5809f029647b499c92170a322d1c52288011d9a27244f792329003271c1e08b1e8dcb1b9414e8335070203fc08388010696048449592411196528c2778916900349041c094a3100200c41c086a90ce603c4438947d26b633e459c4dc5887a547a372c29d046e03fc0838381067243ec37286c7242d1b96956833916ca1b941c04801a7ce4d9a372c4db01e2490490b949f1b7611fc9b58bf715620744886880126da04d43728f011b8a0b6c7c3536d85424c0a558c0f115622d1a4b8c09f12e14dae0278cd926cf035404f957aa6cb032c0e24f9d9f3a544471c41c584020712450c3f309da0fda1a8c35111421bd2953c61512613936a938d0696230bfc1a981f091bb23746cf8b11076533e678d81d1272e2c462cb805d00f615ec58840e181c6039472680e0956f28ec5298ab711c913162628cf896eb4a9c5924485890a0fda4fdcb7513f605444ed535f8e32236c364535d8dd61b2a5f0d45917c227f2764c6151dd92fa65f48ec8a6b7167c1fa5201a4022ce24f9c6cb0b961aa44f94999933245b2550c37315414d662ba861519fe460a9a6c071047d467e2c3919ea6731ccc99c505f8952417a9a4c20d00e200ba99cd1ed11c910562c6841486bf0da41af43598fea0d6299ad027110e3cc2999c33b1c19217e2ad885e86a7029c1a98c730a194ca62c69292a54b48f426c510d97ee443255ed2a5144e0dcc55e52bba3a62952952c37106ee296a940c7a30fe94436400919b03a134fe2228a9e85cb0b9469f4ab7956e0db45124d6b8b0635aa830c29715f9294e52988e49fcb19fca504fc99a2e08fa7c5d3612125379e2c587609b3f379c7f24d118432542c8864ba9832e14925c4c72d0fde489c95d942e91ab52f41cb488384ce3a723f8c1570805143e1338fc880574a0401544f1847a0fb2233c5e70bc23e2c69843ed87da0cd419b93fb08110fb61e583ed0d821624959864f25264fec315823711a90fb61e584f1062a006426d84ed1d2e0e849fd82f10722489435e86c70702050c2a381df08060f5c2cf8bf7046e0a8c5c4856d01a61fc444a90610902143c22583ed03a2200488288450f561eb43bc87d1164a119c07b8e6287db034c0a188e107da220a3f8d3030fe12e2635e85e50bda35c42b88d9f28fd2d5e2878ed8877715e41dd48df80b6088a441d3311a2113c600c829f0c361024201888309e20f9c69883389107179c2f0861b046e183400c88df16ae0bc41c890f90cd235c461b8bf7187e2d3c0a1888291bf179c2f085eb0806186c14c829f0ba200645ab83911a6219a461b853b169e151c0f988df17392d5e204829f27f5237e4c78b0915b22e2406d918d0ec5220e78082cb2b122d5a288d2a511bd06ae4418510827f06ac09f41578dde2d94189815717514c56ac58dbc8cdb19b404052dfa70226926c2c493204510166c28404a5bb006c54c8080a56307948e9527399a208d2906c3f908b53e4633f8b5c9767406c8078ea717663e4207dc1ff241a03ea8b8cb4d12d245062318b44a14f3d147868e011cd615ec3e7503f8226124c69950198af6215a7e9c715001601f26a3c2390811283e5078a1508c624fa698c3911a611a0e37c8fd2835b136c6a340a98bbe02a208dc11b035919ae194868284af181433540e781ce095a2e3c37b16b10a3e2e3828e925f08444974d15841e3452464c8c90031244600c82a1122134361c78d0c9a9712ac6a54d9f841e367a66bc20d19ad337e1088cde8c8f15f432345e986ca17a27e9c4e32939300618a8c009dcb3b94763425fa28e097a784c89324953a5e11d8e970a853bce90a86a724e6397a772c2651fa53b066d490ee9d2f14cc0934ab19e0254447244a11995a066c0cc8e68900f39dc77984991dc91dee5088321156108ee0939279024e006411d858b08720fe440393fb0bca0ec43bd8d7101ae08cc2d44807824e08ec1ff84390b16006411f82a3045e424a11dc4ed024e006440393fb0a6649bc2f285ed07621dec0e5922503be35c435486a301ae08cc95882c9004a480c11d4807824e0064299926f0bda0ec40e5922503c2078c366840d02861aa406b8895100e10dc62992df2a99201e22191c705460a4e11782928477201c1f18403047616a2529c37714760dac5294e95846e45841514d2ba28e1bd22e2c2c70b8a0b12656cf252032065c7534c4ba8562b1a5ffd0f720590d9e1b39500954f2afc514950114872b844dc83c115b1256e2e19481249511f623e895a8f7308ec204425f84be1bd2338d03f22c111f6571846315cd0dbe19c8a890545049e0938187a44a050a093c18711c2049c1c6922501a64d842b691b504160cc411b8295047a2d1c1488a9f06fe0dbc2c585ef184619c42768aa71d290dbe09291ed153e072c0698bf706de3a54276847d1c92429c6aa436f89c62ffc4d0836f138d0a462e1924b28b245c4a404125858e0b1409291c8830f049c2b6873318a60cc416382c5004a04948e485c31895049e91293610ada0064093858b0bde1d8406b912d0026005400b804b030e23840e586cd168e120c52189c506720b1c8a0818d05221ee4553c4e313990a462768541047e0a8c0ae86710521290e093858b225a061c5a3804b0bde0e44611866f126e0c546564937847e214e11582a2830f162c89680170bde) (ReplayFast.packedGroup 6 0x2f644758d1707f23ffa195c2391c46402c69389770db22874aa4874b222e1d3c3c687510e2a1d2489580371ff215ec3248f23133e4d048008237264a3fd4178816113620dd41954a1d8c921cca36cc9770db208dc87746d9831e402c11c8e2312ee3fe44cf81a911ce3ee413182371fea28749928a9720021b6419089b0943b46d406c89be933f08e4711900b1e461c8c0b082371fe91c8e020857b2a921c8c7e9875092ef08dc7fa900b0472388c1b1857b124a3c8c46782e102c21d443a787150f1a4c44800932511d60bc44e9832b065e195c37c867f1a3601fc02c92312ab1250e11c8e22924b06f46938648924702540499003115a3ee2455c0f7124522462bf9188836b3fd400f80131a4e43bc1708f23227a04fc0da488f820222aa439c43122951c3e2dc85b71fb90b762cc87c122561c3c3a988170452086418d886c85af1bd444f9275039d056693a864f039e18bc0ac42d585ba0b5c16a8f3690a347ec4288fd51fb121464708329165d1fee1e691150ab646ba381c5650aba49d4492422d845a0a8a118c23106711c0630182a28dc313140f846b3aa9e0ce232ec03d260a394232dd28d051e1bd22f9cacd12ae118c56945e98d224a4a2cdc7fb197914f68e8882687c30a44588895a876b062c359926703e10d5e5b692391de104861ab812084f718548c441dba2ba4ae4945410f92ee0f8204bc609054501de03b899e80f3090410e827a80ef01e44a1829d00ed01e6513807703f617a44398a2f1456286403c8851146501e62cd92b280ef289c512888f10e628bc2f4863d0e0628cc2f98943145613cc03b885d1462166c2a1407790e628bc2f4863d144a1c0c51984f3194e01dc44781fd029e1e8439687ef244e12fc03a83d7080d01de44783b5143a21cc51785e90c7a1c0c51985f31286036c0fe838b029e14f444886d50dc2196c32e88ef0f421e943ce872d03b61dac424827f012e28a40fe814f2722489c087807700f21c04947488f90e628bc2f4863d0e0628cc18a8fd10cca0764513470383fa138432b8329267d17a6381894303f621cc51785e9146628b43358a25053e21466948a308e0717a45198a2d10e631ca2f9d47d144d17a62f485f30bd228b44398a2f1456223c19b8a25143e31bc1b18a3b16b217842f38a990e0517ce18a8873145e28b426f814f14620cdc51280c1004517a651384f30d350fb634a861d0cbe198417a43b590e628bc14a8a25076a19ac51643b5876a289c14b8295144a21cc517888f146613cc69583351442287c11e8299146217cc3d0878724f60a942f494a921021a4c51183ed06c636d21f6c8510d962a642c583ec9b6b31bc51645e9852a28cc14c8a2514621bec4398a2f1a560cd45108a1f03fa0e4c5158d250d3a17a43548a229a57289c51984f3076a21cc5178a2d0182050c67cc4df1e5d0ed65138295144a0c541948fd1076a28ca653c873145e28a626f8a2c90e721cc51443e189da0f84653845e90e721cc5134a2b9456289a639ccf9145d28ae5168a290a6628ac4cf92b30a862894276866b145d28ae377888f146628ac27985f90bf6006c3494a2b946228cca3e894318e6118c5154c7392ee267c2fe8a31145e31cc5198d2b128628b467cc66b19f134ae0fd8d2898e717f43048c7292ef0f844bb4d298dee28b4a4a8a1e99f30a7451249778dde13b44bb4c73a8fa28641514ab58b822ad25fbc3510de9235e8b188d685870b0c162802518e52fa66da8ea8963f4a346954ab19cca099c73d4aa7863a0c8c58b4a69a1fa409c8208489209124364868f36948b12a458949f388720ec2499cbc51302118c5de40ef80c203ba12bc2571239240e5348948914b2f545e4846313051fee3fd8be91da51b9629985ed21251a8e481826f1ea51a0e85d928087e3038c1f8820101fe44dc91040cb819619222e5d22507e3050c07143518b9609720e2c9331cd5038e92086e506a20a5c14e80e3038a0c5415092ad242e527ca77947d27f613b41f89527186e0c04399868287e352fc90b851928fa071436589f30d52204455340e386a21b9414b829d05424ab490b94ef01c61aeca938c371a0e229419c40e3a9de52fc07192170a324ab40e2829d21ca03c436589f30d521a8c4088aa70ce60cd41f882c519f22a7a1a8c6e5053a08dc14b835091bb53547a84351a1ca0c549569241242e527c91284db0d8e0d44a3e84ed0d06237415080f1260644144e88641174a2fe443c8a7a93a343944e882731f0d23761508ad911ba2bbc3208f872a8a3e12341cb4711c21a0c5224351a97e0d4445e49bb8a762282341ca9f16962cac34189cc91bb03044dd43518ce6039407181e129ce03c4956947d0d1e0fc41a888dd159527464938ef91dee3a249538df68dcb4894372491791ce05fc9744801a8fa35a2372c0f10dca200414e8335046e0a5c07f8107122e52444e38ab124a62fdc399933913a12ac646692650d95245e6dd94a3020e03fc15092ad293e21c4a3e868f02ba24aca58818d21421aa496c8e4d0d952006372829d046e0a5c07f810706722004a1182ff060224aca58891693a34cc47ce49c7887a10ec3684917854203c49209217293e035466c8feb031a00c45fb86a90dea1b2ca93844b122e2fdc5584917922e34a44e849179a5241a2400d2ad24820ce45b28733062a36ec4008bf7293e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19642ac878b0d3e1b9a15ac2b505760e2417d86590c4e49fa195c36304de098c4ad8e9c84fb01d407181b901e6093413e832b059a330411b85cb01dd0cae2bd803701c6552443087490ea21d2c89587150f66445c9a085ad0c220d3c03f832b04863a747ed8f8d17b208dc4758fd71f8e345c0b483f91fc50d3eaa4874922561d4438a857b006e1d2c88b934100ea03c407b80ef046e0d5c76d933111d63b4c1fc8d16865755243a887150e921ddc2bd871300fe002c02b82b505021e2417d427d837209342bd807501c60904925833b0216552443087490ea21d2c3bb8715222e16b4308827d0ede1db43c3876504ee03dcacd807f00160bec15a410b8f46492c07182cd05b2042c151899f121906e60dc824d92b63b920dcc21d0af601d407180ef01e2544416682d9021645dc2e58cc08217170c1a78ccb28b2042c10082070d06172c79b40ef85460e8411f40e3849a3e3c805857b01c603bc711803700b606e475280f72b3651b4498871104ca09bc139860d0ef23ee47fc900d18fe1b1c13c8f09054506e60dc8f23201609347c7859901de388c2bd89251ff2154430685ad27fa208413c8753277209c4131832b2019154680580ef1c4606e4791824d1f1e00dc4928ff9009a016c071857b0aa209e42b082631f72476c72d93d08aa306e479180e31a4e0a8c32481bf256506e6805824d1f1e16640778e2300b6038c2bd812d1a363fd42a88733074206e41e787110e2e1de44108c7f199a16b20dcc24d1f1e03bc711805b201615ec68d8ff50aa2166409687330742215c07181350c0216b49fe881f04f21ecc151884f1ffe06e466a900d0c3a099ca3a8fb88373402c1268f8f01de388c2a881350af6166430085ad103e1ecc4278fff009e016c68d8ff5025a1ccc1d088170ef24a3c178833901c644ac0b190071a4e0fe461d900103723da443190028c0303bc7118163200e09347c7900b0aa204d401b805b0af6346c7fa812d0e660e84071860d0c2a0a8c8068279224e1d643bc87bf0e2a1ecc40b884f26823ffc3d490008aa3016c2bd8d1b0b3255248bf88610e921d2c0b18779222e4a3c2d694330cb2185c41d41b580961b62077c1b5008a00f47ff8ea50aa206d401e8ea500823c8c0228fff000200c40718019049a3e3c80585990af6349c30a85ad102e44ac3bc912904f21b648008f6907ba400c22580a108621b8c07786010366247a36cc06707f602320dac0e3049a3e3c80585990af606d475286d9201a18542d688210ea61c8c8ab46d9836a3a9480580e30af608f46fd8fff26624c2436c41b5a01609347c7859901c615ec42c85ad12a6205c4108fff22561d4c0259157047a3fd49958f23036a16cc046900507f60ffc8008773200d2166805860d0c2a403411e8ff510b2248c80185c1125a3ffc4a1c58b085e17ba496c24d1f1e402c2cc857b17b253d43d587ad04ca1de488b8fb9238a2bf418d91a89247402c30a900d047a3fd442c824d1f1e16642bd89231ffe2f643d587ad2256445c7b491c516be25dc8004923a0161854806823d1fea216412690ef01c600642c586c712461c241328fb90b8636e467d89c5052a3c22491c24d1f1e1d248958f69263a400242cc23d1fea09347c7900b0b3215ec8ab93370ea219fc3d9900717b23ffc09fc58b259d038e1268f8f201616642bd80f101c6400402f8923027e21648ab87490ea21d2c082912b0f66445c75283dd1ed22f648c1844b20063ffc806842f19c2177c7dc485990b2248a09fc923027e216601e81051d4904fe491900b01c640041268f8f00be03c42bd8d27020204140848ea5047a3fd487782e105ba3c8c7b48049254244dc09f90030382503c7dc8859015632a2491d00b01c640041268f8f00be03c42cc857b1c46248c01b807b2a2224c4a2287110e2e185c3bc8821251e2c640a8831b1259038e4e98fff1286012c02880e293a703c41268f8f13a653ec71149d3a01609347c785990af604147528bd926621eb488b823d238a3fd433f8977864e0c6c80383fd13b630cc18640e39e4609347c7900b0af6349c711805b1a36038c7fa494381e2402c2bd824d1f1e250c7118923006e401c49883f90c2a55848064943849a3e3c80585990af6019c98e83fb0ab6162c1f9900d089618542d6930d08d1248e078824d1f1e402c2bd8d271c4600dc02d807b0e2e20845af85cb1fe922ae07b94fa90c710bc218842d1d4a403480480f70b0209cca614723847a1b667fa90ef119e4f7479145519bf64032195d2651f710936805832b05063ee413c857b0472388c11b8ff5052a0a5c11586d91d4a248c1328e510e921d2c8919117049a15442d7867311551b661958297046e3fd411c8e2305063ee436c8f230e46098c4928ff88e470cac14182391c4608dc7fa82970db23c8c1158295124a43bc54d870fa84226c236cc0371f72058446782e10e461d440c787b3276a3ffc60f86e3201a1c3c133861523990cbe2bd886327710cae4a189771e460cac752900b046e3fd4467816105c21d443a787150f661e349889001264a23ac36c82f113a6401c19784dd027525de1958ea512ee09cc132900d1f7228762fa8756933f0de485d49778472388c11b8ff506563a944cf900b27721d443d98715283625da4cfc32b1d4a08e407b8e2292ef400436c900702d201fa36cd00b0af6) (ReplayFast.packedGroup 6 0x1bf20dcc76903723e123b4cf850ed2213c3db8f3700ea0ebc11f878b087a3e1c13382711e263d242ac92e90692038c166954916821d2c1fc911723063d823c5c57b009e1e2c1fc8f611bba4e14078881701a244ac0508b79089a3daa427cf850f321ede11b807a8f333df47c283af1e6e1a6c33f816914351e2e66a8f872296157440782671e251da61d78ad31f0a1da47b083f91efa4ee403d857b0e96445cace82371e6d1da61978f84875f1da47c387991eb20ebc4098e7c875f1e641d78f851c2201ec11b8f371eb20a643c58f1325d24cc462987a9859a0d2407147998f3239f43c58f130ed23e1c306829915fa23cc7b547998f163c4c150878d809e027c9e88e5b01991e2e3b48f870b720ebc708860d04ce2da23b4c3af1c223e1403d82991f0a186c15080190af61da47b085a71a624c923b4cf85075e38443c58e7d0c1a4e1440b912b16f2112c22687688f173e141d78e110c1a01ec07b8ddd1ec2169c36c43af85420ebc3c68f58875f18343db8f8486fb3e141d793b70f6a1c7c1be80f1020a39f41ab8f130dfa3e1c3df90611ed51bf630a827315a50df61d7837d0f161e621bec3af06fa1efc3c58f6a86fb4edc3d5912b086e3dac3d4837d1ec10ebe1d792251a9a470473e43af820a042473e83af15963e1c13786fd1e911b667c286d9015e09941378f131e9208dc1418f851e6e08e447c8e1101c623ac1668ecb00191b662bd8cbf1ca21d4438e87b317b23d6436c8f6b108f08e447a80f71c211b662c5820d0b820d3c30d891d0db120ee2bd8615227e1f923dfce7d007a3e1420582391e0e08f479b87891ec21efc3c68f5908864cc43638c528f7f08f479b8711053a4304a0b8b148f1315ec3c447999ed63e1c2db87991f0a185470187e51eb239f43dec1050f191e2e7c2878d1eb24cc4a7a878b1f0e18543dbce030f311e2e21b8e7d04ca09bc7898f49238e0d2407182cd0f151ea67b4879984723c1a3c6c7111f0a15ec3c681b51ec20eac2cb87991cfa33542188f871ed616dc8c1844d10d2205a3cccf851ec2012c1e195611f0d1e3602591150e231c447ac83ff07f63df47b0878d102e44ac3bc823d04723cdc783913b0ee6321425a83cf1ee91e367c287111eb20fec7b0859707fe3df42bd85af0cfe1e2e11e8f368e2308e41dc808b0e223e1c2788f37008a3c1c3c68e7d0f323df43c58f6b29ea4cc41328c53059a3c4c57f80e28f333e142cc8f370f2301147c8478d9f0a3c1c2cc80890772022c3888f8709e23cdc0228c991ed61e2c7c88f7c8f173c1c7c2808b09e23cdc2bd83fd1ec21e2602f82dd1ed11c467c293b70f5a445c11e82391e6e3c1c67e87111efa0ff47b047119e6e01142c388050f561de4a7a9331190a204c1338c53059a0bc473e8f131b46038a1e7c48105e6038a114c0470fed089e13c80f101dd06e630a8dfb1f0d01ee01b8f070b3215ec02d8075045239f407b893129f251b403d860d1e26274413787110b863d243bc822704f2513c0dc4229806e3c1c2cc857b00b601d465f87891f0e18547af893127fa205c40f882101e209e43bc87150ea608a41e7954927720bc418c826704e23cdc7898f49121a0ce4a3a88cd01de341c57947899e0e1e246fd8f588f1300dc2cc805b0ede22ac11482271cfa0bc413c94f519422eac5aa8f370c2a19cc19c8f87121a49941318f128edf15ec3acd3510eb11db616680e28ed32f347b5474792e649b403080630995095e150801904ad1c8e07b85768db30a8400c91ff00e24e342fe8d7105325292208d16d19be505a1eed12f22560174226841107b90c368ff830c8d3f37447e24697a36a0a8a24ac49517fe415224ac697208212548134697a1ee124481146838f561e443d6467d8dd21bbc16b465b83c6050c313c1bf0a8d189672d85688c3f4e246eb46118ce621b2300d135164900ae01584808b7f028c32d4561a31e025464a445b88b20a3c22d4559850608fa2a8d40508890e9e84c90ad09323d5a1c4c1e503d236521c3ce3705b6387a103c207074d048631c812086af00f4132933c869f17044a1434783ea07e44da434187120e14555433f807a09cc66d82aa866740c47b49038865b00f4125432b98a62382073c5710c06039a17dc6eb1dc646fa15dc3330d2d0ae608787f8856b0a8400c82b50bce1b042f08d92856b2f742a481e3054200642f385e10d76186c6b042b38ad23074069427d908e34ea126c42f2455059e7e6912c82bf16fc68141158b1a45ea07cc8eb1a2d02fe7da90ba80b3065403b40578b3215ec01b805b0b5e207c15187150f6d00d601a82ed0f790036aa4874922561d4438a857b006e1d2c88b93410e9e1e343bb800300ea038c19581b9049a00342c885530b26165402b807b00fa03c407b80f901ea0a8c0778237191e3b6c1ca8eb9264a057c178832d056e0ae433e833b022a492c8cc83411d39015e005805505720aec178833b046a492c7c682651d11003619581b9049a55243a4912b0ea21c542bd80370e96445c9a087b30eee000c2e880e310c216b413e86170c220d3c0a3871300fe0034005805700b20ad41c3833b24960acc15c861f0c4a189c3a386e70fde1e64a17816704ca2f647ed8f8d245e0d1c7eb85a711d62c3c0b886c70b1602fc8ff41678ed20e1c7448277046e0cfc66081670e790ace1c382b305f6)) (q (ReplayFast.packedGroup 6 0x3cc466859900220ea447d82450706088402287090cb61d243a68c9118ca322c89c8623277a27649c348fb802200fc46687090ea21ecc47ac57917b109ee2bc827a919b00446a98dd70c3e15fc0228271118f486410b43838706196c11048a784de33a46ab48a38d6e3342445c4c126e921a613882631e21143e287950e8b0712b42c18d6e90b3010c25688588f8744e488b87c290c73e5483d486197fa35240d684a921a921666b593b090af39ac7a287231df9213e19e826a908f4894533450f84e2143a403c0c30352242c495409580ba0252400c67717f51d56967855b0ea91c4621d93e28a07140c8968015002e2aa2002c00504351bfe04f86fe8b7f2f448a682c6899706ec26284ca81cf1b0c3884027804e039a0f7c1ef0b7d0e260f383888f7f082440047bd8cb624823dbc3b921291ea618393d08ed3170c903430785420c1a3b3c04d019a1bc60d9865b1145109e37784268d2f15d444546678de2199a207c40f2505142e2858d7e8c930e3c78742018402315a041c20f010518e632d864889ff0da4463441b8b1243e20e9c4ff03a6496200dc01b0d910f86353941284bb27dc12e425383062a72039c47b19960c1c2e1820f0bda481c16086c30d6a1c441298073041646d414a83e084a71a4496e869680e701cc23d830705460a1c27a85ed1996170c10782531ac10f960fa81f703f224ea160c0730a6617b423d8ccb0b86083c12982c119f60f9468342c188f601cc2f685c3041e0b0491e84f487cb0a1c2e192650ed10b061838533256601cc12982a319960a1c37a42538a661d9a039c47b060e13cc03986b50d7a08ea039c533256611ec2f6922500e6094c2e18ccb04b6083c14382d684a70e04366422d900e08b400584931dd508b624884ab1ce504ae2488e0680e717b46658073085e2bf4201859f1a2a04ac143958a825717b46658073085e100c2cf8d15086e02ac93781df03ba14cc912818911f6493c1f28639028604ac029841a80e714cc9598307054611ec29983070f52110c1fc83c724de07840ef92b3041e094c160802f045a01ca160c53308f63bcc93781df03ba13b427985ed244a332c0a182c102560a1c20642c1860e0d24160864f04751ea69129265013e52bc6df91331376100a3b3c6a92aea471c3b38e5e8edf3b0c7418ebb1bd61dbc63f4307a55a0a5c1834799aaea54f23c5d0f10ae208cc16346fd942232b475981951e610c1e90b92650b86516437e878b04ba1b1c4ad80a7297e0e44045888f047a056c183869509e91e2e2e1825d004a1b1c4ad86fd041e0b1c2b386e50ad91da612e8afd0ecf0054ab14711999655f4318828712b51bf614b86c30b121bf4949895a8dfb1b0410785890b861ad496e801b19a21bf44ad825d004a532419a823e8dfb49942c4808b25c247a43b046d9a88e46d2309c4ed1a41181696e8cfa86d70e343098acb053e15b48da833116720dac105829505210dae309860506ee0dac5338767170d184e14e8acb13020d8c1bd8b87052a0a7c5818bc50bba56645e146058c0a0a746a646058ada0a7491291c11d1e46d414a8b030662049412191ed170d11d602583ff01190fae2b388a6875f18545b44035893200d21bec031019a43920dcc31d004501ee302845908ba078411e807b0b464bb437a86950d6e151a0c1c967016a28fa03dc60508ba07842a4860508b20fac97184f4801b011c0828c988017002c7be8183001a3d647c2807b1c2208f411c8f371e0e16647c8407b9f0a002c7be87b71e6e1a6c33f8169140201d4005800d0811002e0058f8700f606e41398e7c837300347ac83af08ea0df40dc44758e2206e60068f5900163e1c7c28e1100f6060c8d887b50ea6552413382711e263d243db8559037101ee0058f8700f63dac2db800d1eb2060c2bf827b1f09060e00680451eb101ee7c2818308ea01ec7084475801a3d641d783fd06f9060e7b0800b1f0e00347ac857f0306384442287ad222e1ed438b87ab225600e49a08f84830700347ac83af030500a602d80390afe4ed42cc87ab17564f5c0148b550ef2184c0fd9489164906e697487a91e6d01ee0058f87001a3d6403d94f504ce22b4789400b801a3d641d7800b03071c441be400b801a3d642c38e1103723cdc00593b726621eac62982cd225e038c0c18e7d01ee22aca078f071e260a0c47c4183875e1b1c7c080c5086e3dac0c1921506923c4c64494d91ee9060eaba914f1e2632247ba40c58ada4c9c5b880d2801738440dc8f37001a3d642c380f1018a4edc99894fb23364f5c3d58c531e0e05a4193800b00ba1f6c7be8f6111da345c7ba8f85096a2d542a986c7112a11d2062c1b9001a3d6414e8297047e100c9a685a70db239f407f81070dfa3e9406280c926624d2466b8c5303060e0237ec297053a3cdc69e85e2837338443db8f84801b06e473e800d0f7a3842035c615089a46440358824837300347088711001a38440dc8f871d4602bc37e87bf1ed51bf61d7834f1f0e06e67c2810b8c2a15ec1558c030fc9003637e8f87075e00341a78f6a801b3e1400693b90ea21c7403d81b9108e39f2006cf8500f61bf47c381b91cfa01d41d7826504de3c4c7a485c30506513c085800c812b025401980f707ba4fca37ecf850dfa1edc79b46fd9f0a15d40dc8e7d00660ebc18a80f70c2a4f843cc8f6107f2) (q (ReplayFast.packedGroup 6 0x1d5c14185c3003a0cf6012823724963c9462982cd0b121e2c78b431f9c024edc3da87532a9203c43d691170f5644bc2c392230772470c786831f0a962bec9c285911e7601c419e843f086e3d0c79e8c891b863cfc22588f108120fca19ec01123863c341b480d3264e0cf42258dc31e7a173c2298d23272a1ccc0f686c10c590cf6038867307e613c4792934b0bc50c7e78680f10c1a0c7c79e84631b850c7e64c84370b9e005c2b68ab51a46469a17cce01276a488c3d691170f5644bc3bc85790b322eac5928c7f29f60bc413c934306d6118c07b8e6b086e499479e8dc31e190bce278808b080613c40458f3905f20bcc7a242f99e7213c40458e01060e3c3407894fb276e3bf43d587b5225e1c7c1ab8e6b087e10dc7a18f3d1912370c79f844b11e21ee2179c2a105e62ad415742f380220a842b693610af2380442287ab225e0c1c7868f3d0826370c27b844b055e1b048218c43099a1212157c0110b95060e18a8323030639ac0fe839506d228fc5cc8b150cca4e741578b2105e60e743d2873b034a067428c8175167e1abc90a8d23057a22b428e823e85e71bec8fa8b40855f05cc0ce87350e6e1e3c3cf93bb073a2d043698299248e2bda0c1c27304ca3d1c78683070305098655e8a9d16520dd451f425d84ba09bc139908884bb3be41388ec6849f004412e424da7de49f2122c18f064604bc130879a84272f242318bd483d3188424c81130c89078e8c68ad8838f1664300419b83362dbc4ef831f13d5066e5b58a1681e7498c201405780220a3c5fb401181e6087402b823f048a00442908533149104f6467874f10560b8433c84ab0a9d04e633c800a80af04e402b8d910022091420a858d25c2444c8bd8509189a4ddc6128c2d002a30842bd82d904321d4438e819b184200441228415184a0e3c1c98259027a0d0c615419b802a0e3c1c9838304b2066a09cc01100ae1634122838f0726444c8bd801502720e0c12c819b19163184361826319d1066e13288a70d86341209cc2450022015c284858d22f601d46c88415071e078c0f4838d027a071c09c807718b232cc0cd8381193d04f6008843905e504e6008858d048a45ec284813927721d4438e857b006e0e3c1c9813d1a3a31940cb8c5d0cba33946228d18827b4ee43a591170e921f6c0798599048a0044284858d22f604f4109842f1ebe322a109c0110b1a09148bd8c832226005c37681e918ee14546078c7b09260aba09ec11105b24ee43a887250af60044122858d2226005c284917b006e03cc02d86ed03d20eb41098da10a2a065c607813d09263662109d3b90e96445c008842f1076093a09cc0370022091420a838f072632dc68f8c8705b2044410987490ea21c9438e824d1b9a065c62e81390a0234046228da4849b004421c842d1bae0ef46d24057871e0e4c02b824d047a315417c8ddf04e6099c64892e91a110936126823d18a9093617c824d1bbd0be631182450022332c66a8d090f9e3242126cddb27721d2c88b80f30b323d7a02bc62300ae08f46268037049a375c30f833d05f2085a19ec38f072609cc1338c8725d2340217cc623243109361228011199633541268d01281e321a126c2450022335407b8c8680af08f412683e500ae308419e8c2505da24543a8871d07220be46284391807a0914008858b19960f44615843904ca0d0e62e819718910cf6122801119de30b416d82f92ac2314217cc03d071e0e4c2e8861504e60ef45bf8c45187901f6454939080af140c26d803701e6016c3118057067a086202bc391071a0bb416d82e925ce0e34079805b0b32406401b8315048a0e3c1c986010b5e015c40f860d0e2a24c49fe807d03f605340b687290e5a1e0c3c787a105f20e5c36d83431701140e1c8838d1aba0ce21f2c2450022078c6b4433d8e261d2c07891171dc2183496a424d867a004412286f30c3a09340188011009e012c028860d0a061bcc30e8ccb07c9140e0798c59196e3094391800a87cb188c008804b009e00c407983e50a060b6408882190e96445c77080110096013c0798c87189a3694680805b04ca0eb2311c57b265d140e0798c65185a347c39180e287cb005c3f043838022013c00a838f072609cc133825918c10cf6008804b009e45dc96a42f3a2ee4b5a15bc57b04ca3942127c0f300b64bfc64542458022078c2a483ff048a03cc10e823e848b078c2a48391071a4fea110c3e5128e4b7a05bc42d0a0500461c7838d002248941c040118c46332c05b8011048a0e0c110865b192231ac63082e904c64c3a122c011115603ca05bc62319960914008824f016e339c02287090ea21ecc47a82210cb631a205bc623199609141278011047a01146188c2b04c61c243a887b3016e196c47a8c20816f30c43118ccb1856091412793630022088461280b71239093e626823d1a71091618a93630c46004447d8d531a02098c02282170e921d443bb87b3049e4bd46d9824514da2a3c6e686c12589093e16f8d01062a03cc68f824f05e60cf42aa82b691f723ec18a80f1002224349628383123b03cc2cc92d50c1a254a486c391071a271247dc6230ba2243447d891d07220e3449a491d862a03cc10e8391071a08fc0458dd4921b0c541c8838d07064b2247dc0af114d233602d8b748c47188c46680af04e6229a466c2210cb631ac1388c8a8c47) (ReplayFast.packedGroup 6 0x4e522c8c0112b1515be008957c8a9f00448754521802247c228ac0112355140e008884c8a03004448c44a1802244da242c0110de907c600881f0837327ec5e28b9116e606e44fa446b80221b82179c4a905e5116e171800a8843050c494898512924dec4c343f3824a47b21f4d17b088d0f6e0fe8a90875b1ba46b1438d853a0cdc19883ad071a2c5c91283db14990f9605a837727c90e36912838d139a0cdc19883ad13520f6e1bb8143071e0f421c6c331066e0eb41c688e1244a0f6c53d438d871a2d341988337075a48941ed83f2871b0fa41f2838c87e70fa453c83e514810fa60fd81f5244a252a1c6c659029a2ce44b486f706620cdc1d68315244a29040698b4702860e3405a84e30842223473a863d0e520e8414a823b0ed62be473d826723650f9632c814d06620cdc1d686f728ce489453a83db82860ddc09783d18742039a1d6cadf155e26e45708a9f12b2053432c86f703f6519c56c43a983f227a21c9c9cd062e27721c8caa710590e3e0c7838d140a44144e6438d825e04c45a343838fa615ba1a8c4a10946002a1a1d325229a47fa19ec2d31c390b0694c8afd08b5039e0738f4482b310c43fb40e7867a0b0470080e71e8e16040148f390c2a042c73583432772099c786886b1e7a16dc67f82c11c020d0c9dc80e71e8e042c73582671e1a027c8a380291e720cf4435804f0306450c65a845d2a9218542c083692306152c7708f3b0ce63bf440782372b1a47fc2ae8c5307f205621a1c0e71e8e18542c0874d0f861d2a19ec0e71e8e0cf40858e6a867b039c7a38615067a0d0c79e80291e72060c02787f68687039c7a38615058238040148f39030616dc5b487e504ce39ac786804f27a10cf60148f3901ce3d1c216843b1e7a23cc73542c18582039c7a380291e720cf473584311e7a16dc0c19359036a3cea19ec0e702163d1a160c0291e72012c40e80291e72012c2ab8f4101ce3d1c30a80291e72012c2c08f3b0b2e0b042d5831f8cee442c00542c181ce3d1c30a8581103644e416082f91e190b060148f390096060c0738f4707864f4473540298052380411c8efd01ce3d1c18d8f448053039c7a3857f1e8a4ed43d6911700520b0477e831b8c2a380a160cf4101ce3d1c11b8f250c2a5672014cf452662039c7a382c104ce3c344098e6b013e451c26d80291dfa0a0c4078351002215ac2ae823718a6227c3274029a76a1eb488b87ab0afe0ea47018599005221b42e9863e85f3099c99042f3894e002a160c0e71e8e15fc9aa418381ce3d1c07881831e724edc3d687d11e8a185423541838582060c07f81070116380401b80f101ce3d1c7a286151c36377477e8f3b07f20bcc1338f0d013e22b4141823710ee09649928db123fd0bce0738f470b0203c43868ceb046e3c92160c0e71e8e16040c1808b1c0200dc7358273052e429c7288afd19363cf20c1c0e71e8e0b040c1810504e639aa0c1ce0105820a8407880e71e8e3d1430a8bc513fe4d9414e82f3172e060c79242f381ce3d1c2ba82371bb23bf2160c2a101ce3d1c7a2861515a5039e0088f450af60be4735803d063e039c1608f3905e62014a7a93311e4a1eac1328c53059a1de478685890d6a3c5c318831b1a290b061608e0101ce0c7c17c8e6b007a3d141fd842f1e763cf411e82391e4a1e2477e40e785823804a9d82c11c02039c11e8f2481cf004479c831f05f239ac01e8f450af60da440294f526621eac132922d0ef23c342c486b50b86039c2b8831b90ea164477e859f16ba3cec18d8c84863f0cf4792831f1e8a0b04700833d1e4a0be4735803d0472022477e859906860994786931f1e724cc44a9922d0c1a16243b04343849653d433f8f3907fe3d0219ec2c1047a380218fcf450582380417c8e6b007a15ec7518f39100a0dac3d682392812445c3088efc85f300441608e011e8a011c006810505f210fc3d4823d1e4a1d1c18f83fb07fa3ce47a080451f22166411c8efc863f08e46e742f9858238040068f3d1e8a15ec17c843d1e72011440287ab0ef244bc18f833d1e1a104c6e18c430896113479d806707e634dc11e859109823c947c88f40867b0b0470081051e8a470c9328efd04f225cc02a9126863f0be421e8f45058238042bd8f39008a20143d691170f6a1d4c3d5912f0ef2003402382f31e4a091c91682cd0b123c5c318831f2386499468a8efd04f216446db886c863f3cf41b48f0d0826370c27b8c43089a453c6af8f3b07d20f9c469835e85f30b047008105001a011c7a288190f524f3c11c823d1dfa373c7928599036a0ff479c87911e810b061608e6b1bf601d47a28f39063e0bcc11b82f91df90c7e79c8f450af20b04735807506d23c9411f94f52662470c18f922d059a4f5c2c48f1700ba18c479d85a70ae21ad42de8cdf0b890b060578075214e0d0c005833d0b1601d41c18f3d012a3cec1c682c10ec10e363b48033015e183430d83db10ae47fc14185a7046e10449924383a3c60d3a1a1c0f71e8a0cf42c5857b006602bc03a90a706863cec9f080950c1a0d3c79e434380221ad4073859f1a29029e2e183690eae169c42580a70ae235946b3433d9e8a15ec057807506d23ce407b88ab27ae3bf4853933100aa0a0c3ab85c306790c7e1dc8e01063e3bf46508f2505e60be218fce01276e1ed43a9954906d20c7c73582651e1a)))) (q (q (ReplayFast.packedGroup 6 0x1f0c992861129ae144a308c5c1054210a400a801d225a1fdc278823f07fa150a052c6f50d8e170430886331db2117c0f381490149184615080190b82179c35e86c70de656445ab4511854200643dc861c87db057415080190c9622d20aec2a10032057478c815d05671a3430886910b120a8400c864b123610920aec61b0566057217ac3350a210ace14c82a1046e34f41f6856882bb0a8433086250cc2197c17a8c97066a0a641508e5b264e21c45a7815d0565198615085eb01a5197e150861b244a45ac069843724d6117217ac2a1086a197c33082f501a61b5c34d823f103213cc9e746d78d1e14da090c1210e651a261fc92488cd3170464c84370ef918d613887428c4716242f2859f0ae1168603180610de114162c887a923b2130c282848489b3039410086348843127436b43798cd210d20e4c17f06f207221f5d29905450176226805c87d353f4a26847e845f2c141178c6716110f1e4658f62845f0fa41e3822f12c607fc58686f908420e7c3d089c307d62c22210c3e9161a270c19483c687d30fa411782a287d72c14586801b08f6136c2768b8916150fa693c8b08878f0a7c580422f852e08ba147c6150d2d0a266ad863e84630e3c53a422fa4822c2202ecb7900ba467208ac581118d03ae11e90e4803703ac4269241244a14cc11785eb0a8e077400d83c718ce275c8af868907d205246e984d8803708bc0758533249200542f58115088e151c0ee884d2482006493e92711eb617ec2fc818900361a22117c47b01d608c4117869109ea21342f49241003249e41f5867d0672035c242828916c908c6075884d045e17a49688691248200649129279078e49bc1fc81dd03be0784210814324ea4fec1188fcb0d6208ac01793ad0b910a3600c82a30c063f9a117c22f051a0a3c1e3926f03ba0fa6075922524f210848de8380851f03ac11786b9109a490400c9279051e11ec16b823f05130a24151428f909a0f4a146c0eb051a4b4423d428d845e11ec11f80eb07d20a3c14693d3002a02ac906924887d303ac35c8cd10d86213492092250a6615bc8ee83e909b30f1c8a18446845f08bc075853325b6150a117c0eb109a490400c853324f20a8c144822f0ade035c31186ce884303ac426924918ce193a04acf29012a3caa095c6d123ca1b22075c24d109a48942999279084249bc2a181dd259e13b40758481187e1b3436480730fe903ae075884d0a66150c9679225028649e4920812b09b2168449444d98842489407581430a6649bc0ee8149109a150c967812b09da319c93c924109b221142d0c0f7045a271c8f28dc489b348940758143001614cc93c924105d2039c447838101ee1aa46e2822c8843093491280eb0286213492080190a6649e48bd911307a6004c00b88570d521b3436485e5085e01cc2a185470d5607740ef81e10fea536409588750dde10842d084d8911f1904171894f133a21e44bf44218286108243acd710a21215e91292790702215a42dc7df117224e2356c27315610f668ab8d1084770a4c15140eb909a490400c92250a6649e435685e5085e10f42f585430a8e07740ef81e107b2362442d83c718ce48341fc83ff047601cc35e8381015a23a40758c8c90b71ab49209225085e1aac2f5927910b62e6459e8acf172a29ac4fc8bd3130652340978175016a52ca42dc5330a8e07842a1884d248213bc88988a500264b621ecc5330d5a150c26d85eb087a10bc91292792482216c1ec84ef167a2e5453589f917aa27eca3543d982860ce41ec8339162a212c59e43d9962a0f641519133258e17cc37e8dad10d62cea42dc5330d5a151c0f081dd0a8617ac91292792482319c27683ff27f608ec03986bd07020a8c11f829305123432425c84b00160b64071484b85b6216a356c53310951686151829322662282075cd7101d616849e98603057e1ab2435ccc105da181e78582651cd10a4e303829290af213492080190a6649e436886e513ae0ec41518547045e078467a8293036a01ca1a2d167068a05cc541412b9ca6002c0958e0a909b17b4299858d10971b2435486d1244a49e41c04421845a03dc2104517aa9200dc28b4845925225b44b7937b128920ee1ff8ea28c27252c539846314f100460088612900f004440344cb8022132a33ec0110cf9095e008825682cf00440b342b380220aca41cc01122d10b5e00882d6903f004444740cb8022032a1dac011076920760088b1e87e300441f847f780224d6a3f0c0111621048600881208faf00445f047d3802235da1a9c01106a5131600884c4869b00441a647c380224c523dcc0111ae5097e008825e8523004414847a9802220e23c8c01124ad03ae00880ea8f17004483f41b7802206da285c0110a151e0e0088ac8881b004420647698022479a213c011084d1d1e0088dbc8a1b004428647378022428239ac0112845080600882008e4b00448524723802246122e4c0110b911c2600890428deb004468546f380223582212c011084906be00881ae8d7f004435f46ed8022362a370c0111af51b6e0088d8e8d5f00446a2465d802235d232dc0111a4919160088d068c7f004458d462d802224aa311c01110e901be008806e8b3f00442cf4435802210d230fc011113d18460088c228c03004461b45d380222a022e5c01113f9171600887d68b7b004495145ab8022) (ReplayFast.packedGroup 6 0x5e60d880c70186242c3164129835e054c7da40b3847a0aba058c1f5064e510a056c0b114ba26a429c80ad14ee19ac53a40b18a7202b453b89a914820a744a581fb053e29e437b949514e902b65338d9709d214e452e93810df226a4194839f0f421cb41d680ad286e29341ed84e314e902b6274894b021e29cc06e8a5d0a7226a419486f9075a03ec0578553289607840ee9381073e1e743b587a50f9a1e9c1c284ed113a0f5c1b08299146e01dc2fb884909a24e6c05880b3043a0904121840b015a3fbc0868129149a19640a6821f0dae1bc438284fd02f10d8627685532896077c7d681dd14ba13a49c085390df226a4194839f0f3a1dac3d08787021e29cc4a5889b06c10eb627685532896077c7d681dd14ba13a49c085390df226a4194839f0f3a1dac3d08787021e29cc4a5889b00ea0d8614c8409146e01dc2fb884909a20874120824314ae0d84938858b07590d8629c8361054a50cc526914d02520afc39384828aa713a42a9453994f614e4533889b0ae713cc2a183c70bc2179c30d85559532180229cca7b0a7251f45334553821e184a29cca7b135229e42a98335149a05344a58a670a7229d426f8a77021e118c5394539862a14e452e89a90046241c53a455394f6299c27989a90a72297444089b314ee293418e89a914ea050c4838cf88a73286453342898bda17941444515826204dc4e54511826204d451f44f98cee01041768915266e1d3c2a9882b1975139e90480510a72442223bc06100c61e42002c2e90b0a188430c84f9106220dc3ed8753000a11da249d2e10d35116e6fa82711bd50df69e78625251201843b34301a09a32e45b442fda09e41342c0920512290bbe3a7855522e50b1e01b950c858b1244249800a82074f3c023897327da040c28a42b185c2116a12fc2870b5600943a087348423027c94841dba9b2328a0cfc12f06e6039a0c1c7e11d41025e14e8315004e18c431e823d012e097c19c90f505fe076c057810701fe18b410887350a1a4a7c0b8818b21d24a4c92685730b12060c03b945f068e039c130840901e60f5c15882c511c22a8c54d89b10df2146c1cf923f033d0b1603b82a115de0dcc62589b50dee4b0c2768ac285632a84560418381e2143c6a782b103064da402d8dc885634ffc74341838562060c24b9078856321a413184971fbd093e7438dc883b7097c318917d04be0a5c0ed833905fe49d4104824e83b7097c14b8339060208f41508315004e0a9431e881105624904a779225297201dc24283470d52076a158c25f2525076e1b381da84bf009c318868d066a097a04bc0270c624ca4346809704bf0b1c092802504bd084608380ff06a618b204bc3352651009e36280270a8501f6158864e80a70a5c30540278d8a485c3629225004e4acc1c040278d8601f401386c508924894152834906f6084404b83630c7a050c110805303b608f46d54211858a025e1bd86c300fa1b140138449012e1ae431882110bc6193439f9594858b1b0c03e86c5004e489404b863d08920dec1a48363054a442411081db1b560aa417e823d0f6e161c6cf83b3100a197c14788fc83b701dc4dc8a9f157e04bc46a82ee812f1b0c0ed82c5012d076e3629216812f18c404b86b90422076c16b861f0ab6139c008893283b718c401386c5058e01f400f8cc506f60d240ed875b0d724894288860d0bfe48d4939864d06fa0aa46cf87b70e85144631880270d8a025c662837b0692076c3ad922504220a8c301864d06fa184c1c78339138a1ab479a437d8fbe01dc55f8add153e21e456c4097998a0dec36286b90422151c1be81e1012e1ae4341861f1072131c22f437d8bfa139c16b42c580fa009c362844880fb009c36286310422163403e82c9058a310400b80250c9e442c3be844680fb01f400b834d8036442a03ec631058e1634108807d1236144203ec63106f6163410887010d8a18c4163858d0d720844aca87031ae1009e35c92250c621ea41bd9203058e00ac42982a30cda01f42c68027295d01f691292031b7e034c362821100fa1474220407da44a1ea4901837b0c620b1c015885306920a8c8b080d3015e1b141b182a50882028403e85430c7a136c11f831516760d34481872f05de24a409b846317910d364ff8a6f025e1cbc177407d881218c416393f50d8a08fc201834d111605249d1402b8c6248943d49203058e36fc069837b069202bc9fa86c50d720d8c108863d0c1a0fb446186830be217fc48d85fd0b1a43a422080a10a3a3d6c1be81491f1212d4015840311161022015c2f1054a1abc01584db173216c44708b3d13962bdc4b38b29147e1a1437c813100fa46045d58cc91e9516c62d8872f05de04dc09789f88e5f1e043bf873b0e5e1e849f2879b13cd16c64a48a71134e29ac52d8a350d0a04d48c08bab0b623d2a3d4c631244a480c164477d8d72565452890c68e871a5c5d588fc8e830a1412c420181fe0802267c2a10032246a1f5c4cf07d5051e13c81470c050a1e143949a8e7f180c48d82a28007000ca72473d80061cfa385c0030e811bc6001870a8dcf000c39e46d780061b9a341c6b909091986025910a8cbf1664341463387fe5542312c063251118466b88a990671144e829861520a106b60d68bfd10c20bcc7bb40a58c36179c15080190b821bd454c86bd0de61ee43638299014a)) (q (ReplayFast.packedGroup 6 0x391c08dc44d0c2a20342a6409d813a14aca4f80d28233050408d8daf023218b204ed243013a013c00792ef0abe158c09181030ad24c9c3e281848247060407f8107018611ac87f906d0355027602794c101a60354a5193b301fe041c04e8d43030a18dc235400f87f2490c1fc82f30406003c487819109a64b9472b8ee929de08a205cc2e705d2002a007c3f924560fe4aa882f30406048c18f839f21a2003c5248e56801f1614774803d1ee612ac0cb82ed122a34cc3a8800f0e3a03dc05c439f87f2064218fc2f304060fe40c890c885e70fe426087fa851f010413882e7263508a607b8980844f0abc11f420387f2048c92183cd222a0644aa8890f21ca156c00983f50982080c113810b1bdd089e30a810b1dd639cc8e582ed0e96446c88b8e850a9619e411b8eae84073b9c72a8273001105f6171876c82530a3c6a38229051e10041018549041608f49568543040a45ac0ef861b0c1a462c00c82f30bc21c9c10786bb0bce47f43008783062204a42cf8ecb02fa089c0a1933917650bce14c8229a55a08a42a1847b041e1a6c0ac428f840644642a14229847a080a113c85b0b36066a101d2ad2616006420384092346080c2a1861b087218042d182990bc234c431f840510fd080e101801b2a45080e95691a30546083c8c58202841f1b042a14203a55a0d3c89980191d2e364c43890810b3e170c60a41598d821b1c0934129881a16447624103809e0562062c8ff11f9029e22280ac812b1f54990406b812a39a40628f271bf63ccc79a85750c2a025473480c51e4e029c2ae806b08623cac2db85d5104a445c081880f1e160e1411c8dfe82073ccc79a85750c2a3b8477d406b818a3c9c04a8e69009e4454062806b1e4d029e04a8e69018a3c9c97780c51e4e025473484310876083a04ac0951bfe040c79a810b1e65025679980f700ea0314793810b1e6a162c11f857b014e377479487cf012a3c2c14c861b24b6492a053c60d012b15ec03a823f018a3c9c0858f350b161f3c78583070ec2156492582a3069e10e41bd8893014e0252062c129052e08a430682031e6a3ccc18f8e6929ea4edc3d58779073e3c2c1318f2526621b0c36380c48253080c79a810316ce0c7c1148f330af237fc73494f5276e3544794860d0f561de41cf8f0b04c63c9411380710d8e4cc499281290d860316425828f018904a6106831f1cd23ccc1018f35020603fc083829d02520e041da86c30b9e0bca113d3b70f561de47998dff1df653ec1138c7e873f040c6ff9265238609e463f8efa863f080c79a81031bfe3ccc19788ab29ea4cc47858efb04de1d5c79280ab0d860bce1cf8f2a84530ee41148103063e39a41798f0b23863bec73f8f3285e70c7c73494f504ce098c79a8f2502061b1c7988f33276e1eac3d887ad266220243e886c305e60e7c4258f2b051e2f342e7844b09ee11a49bf8522863f0c7c799432f8126161c13286dc863f0c7c081810b1e690c7e6ff85792b0108a679a82031e4d083e00d84408207083c785831f1e4e53d413282631cd23c940828103045208e477d420f863e3c9c10783070b860cbc792933129ea314c169826f0b123c547348047013e470c78f8efb299208a4960432f84723bec18f8f2726620c1c11486c310964f3c458431f8b16012c18f953b07fe44b421e8e6904de462c792431faa763ccc2bd831f1ca237ec734431f87f63ca4799857b0e921d2c8959117270a18341a78f2b04723da477d42299e6601142cc93b7266253d45ae87ab0f6244ac3bc880904523cbc1fe8f291ed232bc7958279001a2bf430342298cee002c36086c31e623c9424d83770a4901ae79a806b1bfe3ccc30a810b1cd2013c1148f29047e53c403880d11e5616dc1c28b691e1609c49e885590c863c94094932484530cbc6ee826701e24f44785406b9e6a3ccc02583fb07fe022c794806b1cd209cc18f406ba7a208a47858f2b04ce01aa18fcf2f1e663cd430a8adf11861a6418f8ae0851f3cc489784371e56104c64484f729b23cb2101c045051e3cca0e4c203039105561a7842f0149054e1a49353013e368c2b5874105924fd4286801702a618b40aa439f8402002c2c28c5310960e7c07b8e69075a3cd430a83851e160d246d192e905e20a0c7458efa875b03dc73483af075a3c2a1d7c0f71cd21b1c798840b001602642dd83db1e5237ec1d78f2714ca44cc1dd87c90f56118c8978e0316f6322477d8f2f11e23cb21edc54d089a1f1c3dd43af8b7602643638f31001616146fd8f2714ca0eec3e4822f0f561eb4231912f222e380c2d6854b0826165433a84fb0ee90e7e100840b00161614629884b075e3cd41cf844b226623e478580990b761f3c3e48e691bf63c9a1d7c03718a6212c005861502160e142bb8e691e164c8c77d439f840200dc02e8f2900161614629884b073e39a4a078f0b0692397c14380250b550e7e629884b073e0eb61a49574873f314c3638f3104023c2c6fd8f2714ca0eeca7d87ab1df644bcac691ff191210242608f2c870b16ec13383ae86c31a34341864b0c9a180a100c2b1237503862888515134d0346218804f014201c42d3820d276603441008b37020e038414b8cd6801303dc2c08e51163a1d44004938a861b1bf40564243a2da0fdc2d1830c8383070c0e08d54843f053ca1e41af803217ac6c488531519) (q (ReplayFast.packedGroup 6 0x186c6984127824e180407092ad0d8e081c02186c102aa036458a415589ea19bc5bb412781c2010c36382070d8232045cc40e1a8fa14cc02186c7040e178a06ac14300d6030607090e6808714cc36080430d36489406080d5238245ac5b68bc681ab010c95640c18252010e91286c701aa08947538eb502aa1b04021858b1bf204fc007876100d637a46298eab1d1a098c060851680871b0406a82250d8e010c0e580ba8087089406a8ea90372055436386c10086049c276816680873ae464095930a0a12040358e9f05aa010c2c14225837205542b68dbb0f8a1b1c3608dbb21d2314c6fd89af168d072e75c8ea71d523abc175862110b106e697280d502aa15b436386c1039646d45df81b924023a9a0dccdbb09060eda06ac4db02aa1b1c36080d52b2648940dc8207044a072c45e422589da035611284f301a9089605781550d8e1b0491281670373049c8e0416782aa48949b086c70d8203c4183820709ea022c2a08cc31b0e47242018df918a6239478e4155a44a055436386c10bd6059c150814300d602b40ca901f202a12640f1416782aa02bc2f085e70d8e0da435d8435247a186c36085eb0c1a16440b38f6f23aa16945d98481053e0a644ad933882ab0a8436386c10d7648948b58ea71d7217842f38369086a48f430d814300d6517c0e591b5081a03f47578375106903f60a189ef00d5035697286c7236a1b040e595930a660da434d8c8101b247f426d840d177e392c0dc40cfa8be02ee0a1806a80bb050c02e409381aa344c376405da8be26fc035403381ce01ac16f88e4800700cc717904b00ba409405d822520963e5c049805d204a000c07e91ad276e380c99887b508c61d4c0678eb11e9e45643618fc119561d841a486c70f31033e02e9025276e1eac89780331c5e03f40238669058a40dc6e18fc08127183402e82f32049017602e860d006638bc07e8093063e40dc98e80cf205d024e0198e2f209603f47588093209a0f4c1fd83c3205d024e0198e2f009603f4889805d007a412c2bd8093006638bc1fd902f0b2e0eac30680331c5e3fbc14c82390b5a04343d18f97102e432c7e0409380ba1834049904b006638bc0da902f0b2e15ec2d6881722560ba412882391f2e3da40aa903685d300cc7179197012600cc71781b5205e0174306904b0af63b8440b882122561d4c7b48e511d620c7c81b42519972027c3ca405d81fa00cc717804b00ba444a067c239089a1f8c7cb87bb1ed101760198e2f009604a40678093197201743ca40cfa09604a4826861508f62b7a001d04b00064094067857b04a20d3c81b8dfb1d62242412880fd019e000c8128dfb1d6209947e0801b0ec1055618f81551e9d094606785eb019e000c81280331c5e03f409492f0819f00cc717823900064094067831f206e412c8268615006638bc07e8f97263a139481740cfa096413430a857501263ac465c895d0fca033ca0785b5011e311c7e04225806608e47174003a09600cc71780030177413418d91968007024c82580331c5e03f405d8eb1008e19a481b82e91f820bcc3068617000609e46494003a76e1eac8978dc3089e412c2dd841301321eb488b8779224600cc717883f04a2098c35082391f2e21b42cc933100060892179c0331c5e412c701919685d302ec75882c5806638bc049804700bb01749e840bba76e1ed43a9871f209615e41dc80331c5e03f405783571f8208e47cb8e031ca24cc43068f4f0ec21b0c3638cab06921e62049d04b006638bc07881051d6202ec2bd83071f82099404982c516c64092162c2c5017700cc71781051d6200f4078904b209a15d430a8cb9017640dc14b940f05e5046e23194f880fb445c89c913f0bb10176aaa91428067412c019904d0c2a01746148f9702163ac403e90370b6e0e145b48fc104e2027c141901704b20d2407c811b205d01f6456831f0f2a46b202ec0750066413402e903708120c7c0858eb080bb00cc82685b705d201d46148f9701fa1024203861506020e145b4804f1f8209c440791430506405c2b581bd264a01ac03e82fc806704a41cf8eb101ee00cc03a8c291f2e15ec1d68fc1115a1564183903712ae01747a7902f11f236021d6c7cf1d610e7e03a8c291f2e470c7e0839f19aa0eb480b826323590eb603a8c291f2e03f42bd839f19aa409401b91c31f8208349da87ab0f6a1eb4895912f0e2e445c9a0902f1a2e56342258dc3206e1704229923d0de90e7e6fd8408863f03f408182e910e50bce57e8fc085d3412c0458e2f080e102411f829700e24c94174904d02163ac408380ff01a240dc1c28fc1013e25c412c8c1b04850ba60458409058b412c07883071f8237eca7c8eb084534cd44438d8484071be434388430f4e23ba0d5cc0b02ea068a0c2c4ef2aa906064e2833900d5050652381238286039a090c6ad156209947884119823a4a5a067c8650555030e061890b0e4502765ad8b3513aa19ac5b0406d921e4894036409b858a43442558f7280db014c90b80d280a702749128541248613cc027811922a615742ad8b432216003c04d93e311761bb46dd82a100da014c35f406d80da089a04dc55d22de013c748935d08b2048c067809b024245c2091c55d22de4d7407f812101e21b2c354864307e2081c47280e70e0e3c74a2f812305ca3a4a090c12118a5048e839908720de) (ReplayFast.packedGroup 6 0x43c9128a07015a034c502841306ea119401692290fb24cc43a995491d9d0646150893d13d207fc1168a0d040605dc18a933b0f3a1dac00880dd08961be430689b9053248944e08191015a034c8ef82411b3e02d495a89270487497c7454203854224f406e844b13d208b450686f90c1a27d44dc82991382489405680b506ea556491487a10f3a01d43f7876b0812100c8ef84db09da0f5c8ff8a07047e195c91b831509e2080c72c8e8a845b27d4444857283df13cc094416781e226e44f4860d234218544fa81ef015a4eec3cf8765046a09040b38a0d09e60a8c74a9161002e351a0b3c60d01e2059a0f7c0f10c1a27d49808a0d02cf23445058615137227d407891a5021e281c32b867313d2270494c860901da0f5c1f181ef0456059c338955d048208b42f1885c845b062c3d0879f0fde1d94116814b046a07c410280ac846b0dd405a8276845b1fe425f41ef8ce623044f481ff26761e843f780f113ba270414c89f5234a4a64ab783d7140e0ae491b4191927a27042688a0282ef0a7c00b8011045a01b40bb84ed04a206442f18456832308d4008822d02ee005c14f84ed04a2230c036824303de207485d82050321090e2f18daa846b005c14f9225015a178c0184177853208b4487823f02ee005c0089115079a142427a80130ab608d41f08998845b0a7c0bb80170022230c2a481df09ae1fe42f18002832301442e9417780220a640bb932500e2003c8af834304861c9ca6c4177847e012c2ab415da06219dc81a413b876636ac0b08120802f005c279869b2412005c50c8537136602b40bb8031871e01aa00bc0310a12136c1dc84ef03221a543288665002e14644fa89fb17822efc25e87ed0fce12bc09a8b38802f00c42779115002e0f342af91d10a120644524806d2aa2000400786730022057409d8aca82bb4344866904521620b8ca14413b84e63abc7738def045a04ec73940318a121a6a008c0310022183446491fd00620044159803100220574215860d0c36162c6f6912d07be005400b8299046e0bd43d18733153e0c7c88d837e806310ac008922b060a10f415082990b1644b400a87a325de37b411b829f0c1a232430d85e10f060fd4018856702aa0ce21fac8c907e900c6018801724160b2418f837f0e66446a21ec0110b16186c2b7864e8873446c74143058022186c182856f0b1644b40258f6f0d6a334411f430580220a6414f842b0542186c2c585d11bda44b49778c53002600540258969153e2cac57c8b470f4608fc06d86a303fe03dc3b18b2318b608b430086e924e60c141ad415f8c3610d42d4815e885f13b4094442b80220a7c30688c924560d3c2c5861b0f7244b4025842b001e04a2215c23f27f6101a209c0ad016a078c49e897b132a19ac4c8434f8b161af430d82990f724b32128cabf15c22b6c56c866b137100462c583cd002204a20b3d1932535004641d834f0022010c0b3823f04a205da008c58b002213cc1e640118b160f341a784130032162c9b0815f0ada51bc41d92b3126e00421a7c4130032162c9b0815f069e003c2b6912528de379c1c6828d0c8a078449981590a8d104e2098127083b0abc20cc6c1242d104e0458ea2880b027ca5743f788b609cc1378e4487eb1aa46b8864887e3041406943939a1e0e4600184a300d5084603582e7203900a617082df005106a60238211268a16840d44127824e485a0bbc82d07220e4a075cd2d17da3d5c25290ac81d305dc2424001a1ca425400083f101d200c41ff91150a8249ba074c3df212a439400083f107fe4b440758031259e243c2af8c81192e111c07484ef242e151c96091d1287d03a696785630aba0ffc90b81b5279e4b04074842a87bf42548728001027e0fc2000c00101d6136c84a849321c900060758041007a136c84a90e5000200c4339808b07f600647378c070d3639e42cb858d0af616bc40b912b07be447425a84b7089a39cc738862f2aae442c20e85710472219a1f8c041299d0f6e2c68631099d0ede1c780e6873f170405285ee8713000c71a8271053638941db83db1bfe0e241cf8c111c4d0e7e020950b0ea2202c04f804f073e52bc718818f093e14921c4ce35053609c471283b707b637fc020950b0ea21ecc04f80ff020e0a5c90f838923621594713804f19ae08fa1edc29b1c6a09c471283bb813e4d140658fb6876f054c70f82d9076b4bdc03543af829e11bca3884ba8047053c01143ad9786147c5e0439f88761bfa1bcd55522590cae0b99284863f54fc131826f1d310c06462882483530da48ed809f035206cc497802f11ce0a14250417b890e1e5a0a2c14507fe012c11e801b22161a6c67b817b1d8223820dbc419224905ee34d8cf70655051611e92e1028a325c02591130aba156cab08e9a828b4b840259115138e4b840259561028a314c470817b04ba115c33c90a882f7314c54e41458286012c88a81450a6a05ea0a2c6250096023403081b7009644540bd92c1028905ee1b4817b257d0bf607382e129b50bce85482eb84e24482174c16518c50b56385877104fd0b1694c9279054500860098021003e528c45f4251846e1b62112c6b50909081e0e68df10159072e11e8406837306e40218b1502cf1b1c1b486bb02ce179c2f0837883731b1c8da41678d8e46d409386c70d82059c74b8b990085059e36080d882ab))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc2c48329244a02cc2c58083024a020c11e8237054609e41308290865303cc2c5808301660ca4459860912650ca607986c70a86489405985890b16020c09286f50d1e050c27a84c709860fac44a88a4816703cc2c480b281e703cc20c80b301e50b7609484f31d2d03ce912876126c215b4194823d046e03cc04182dd024a0a8c146827903ce0a441af8a5485bb1b0416e40f3847a0ca42b6922b025213cc74b83f901e50ca62b687610d8e485c16ed2b30a8e0784146429181a647043b74125866249e4105829f07420a542b68291024a48940a1873316710b2637984f48463019c3fb41fd8bce17842aa41e3828624a403540dd968e08c45f781fd15b22efc14f8167173a0dc406e8bf1260255ac05681e3059103765df823117de0a7c5ce816706462b640fe898f01ba03dc16e922501590b76191837103f60e5c3d2873b0f421cb41f2824509b609de28c8542846307f44c78ad9177e118c5f2810f17d6489405681e306ee08c45ce82dd04ee2fc216ed56b02ce0b2628c824484ef02b4457816684632efc50c8bf10286059c118825d864e0f420fecad9177e059c12e8bf1244a0a745ce9535065206440fe803084cb12bc203425da8fa2efa0fec08b242e1b1415740dd83fa4cec3d087a50e5a1c849f48beb2896043c1028be5015a037442a424789de150a0bed4750c39047628e94928237179c2f08a990de9042623591da820311dc944409ba27a4a22046c71b0ca5020e07084f080c709cc441401f80c613148708247003e3be401e8083216e165c11e823920b63ec402f878905ba42fc6fe808d2512002c158827708c6259a046c2a1052e2bf47f48265023607d2041c4c51df2091c00f8101023a4b3c2ad855d0992023494480f1281e3fa414b8082811b091c080811d098a4b3c2ad93c9089613242ae800f003e012c005809b21be10b485f9133047a416c9958749225e370c7f4808d0107020c40f409b823a04043aa90d10016044c77c809b032e04246994101803e091c0809289215a4cc4084c2b1079d040685693310212040411e905b0b8a0ac2031c01f048e1f7200fc01f001601040328fb100ce42dc02a811d048e08f482d82b10b3a438426282dd266e2bd489d401f803e49da030c06100c600740828766823b134c77c803d09a24384123823d20b6116c11c8fb1065a53a412e8265056205f47f4811d06920b248e3855f22aa4bc2269c4d1047a091c08282391f62131487090db20b6116c34d8b5f178e205c218912b217e3da40da90b689a3438486d90ad008a467c40287ad222e08e47d88cfd079f08f482d4247a1c208f482d83cf215a091c1589330848f0f3c8568045233e4c2411e905b079e42b402482471b5205f21e7c23d20b6022c1ff81b521b6116c85b90e1098a2c6440b912b0ef208e47d8913b0ee6321425a83cf21a113162c09046883b33b467140e1883a038490b430d839a0c3220ec08b0839114635e859f2b2608b2037c01f031a01ba213c69b11c10f461e8806a83eb2b7c56989bd03ea2bac633927915e22b1c3358ae683eb07d44de432186424ada0fac1f515be55542768ad283eb2a9403b8ae703ea2acc18c80cf084e2b1c19c887909de1c9c57641f583ea0d8c21e8ac7066246d20fac1f5084f49e456f41f58282056c3378ae700ee07d4563838106460e5c35488790f4a121457687cd0be214a40c5942d2572102c213895d15be4d5c57280dd08a20f5ca1b8ad2884f08249208521084d06960d280ac87470e8c15142b98572212a25fc459097e1b1c97942b985c60ae225fc4bf13e6548a25fc4f119023a5a25ec641178d12ee2cb84b78af609da257c06d0805126e2318ba6836706cc2a3449395120ce2235c1b30c4d11a611b881488cb166480c445ba5523004001444f95fa3b7a02cc27500b1111607b93e0887b0dcc1b88076885749e4095432b84e2540a10fc36d0655014e21d80528147137c10f40578146015a17cc58105f10cf6137833c858f011416343a983ea0ea2167c1e7059d0aee0f582ba8827006c44c43f58b9215c21f1c14520be418a1efc3b119e90ede1b48f8a83e31f5c0f8437f86c64aea1bdc6e90ccd0d4e01c889086870da4372430580ce4d32167c1dd06a50aee0ef84c48573002c07182cf10950a2e1458f7f1eaa123c7b8428ba12e12a462f4277985e233a0f6c56f03d908b697e8fc8834b0a2c4b441a39ee618547b84191845a02b20b3c9f51372064450582bb13d2489405693bb0f4a1cec0b3949f1412281444b89cc82cf26e415d89e90322282c91280ad27761e9439d87a1107a1fbc1ba83a904ee283437d893d016a469415c810f140e281432b81670d020c140d181a503aa126425e4305895612440ce81d509790bd62f18031815a050c01842bb83220e344dc829d127a282c8da836306f60a544f189c10bba56645044277a44a51f415d89e30d5202b40c88a0b127a09dc0f783e10d92171c504851913d226e40ba86fb034509de05689cd02860e3c13b80e706ee26e215dc1ef05ea0f8450480ad28fa560c27989cd140a02b4882921d2b0a050c00589dd05a20aec43c89e885eb02b44e68143071e0db407382778d8a55aa116c143076d064614f81908407198c61d8b271196193448d8484832327a41168a0d0df20a8449e860d0322280c8af8299002227044dc80db13ea) (ReplayFast.packedGroup 6 0x1eac3bc82c50882471c1aa865b0672088e657906b05e20af41118bd700b6390a162d3272796532472182f111bd0ad62548d0e85231e1480d408d806e020c842818f08d60bcc761808d0639097e73c82731f05095e1a4825e848b00e430e4133807249c208ec2a10072047409993cf258218748a3927700d6030472d93171b562b2a099c11d053e00e430e91eb1731047608e8133053e00e446181d90bc504760cd82570072021430e847b0bf2091420982a1003200e4299811c826704cc0cd82570542006401c80850c3a17e423d82450522047422442918a6604ca122ce5b00720a8401292030a5904ce06e81670336095c14f80390542183414c80890472230c30e81d90bf617e412284ed04a20a449d38205169e0fa415a806b186a04cc09a933122363e4a15ac039054245e48eb429181ba059c01c82a101a602b46d58131188e42ec035424581ba059c29b8745015a103c1224257803605da0cdc03922bd02ce059815482bf12b4589414987160b52019c22b06210046019820f0022179436183690d6a1b0401c8083242e556c30284f50de6151c0a381df0c5e4a9208fc14301820984073403383de00440708039058a0b7c2f284030112021442f86c306d21ad491286c10072020c2b883f50c5618c4317814309fe4acc2a38ab70066077c17e83e3061e066c14840118d82150c91280ad0d861ad4360863d0072020c26d946f26c21c2430f865100222f1c1b584f507522e442089213267d004601c946f156a1164008836901c2100c6a680850112350c07080390ec203745f3842f2566146c6cd825080730a8400c811f007217ac30d81490b12004420084030472057c37482d68293047c01c85eb054200642f38257002208e40af86e90112021420082b50c36020c21780dd0086125420695910292350a15ac0390bd60a7c0f785e284af00e42f5811f0022100a0dcc1b90a850296a7a8e38807317ac08f82a1244a034c8e08257007214a4ac84039a44a0a8406991c104ae1aac008829f023e489415080d32382095c306909d0caa4f3c0528d230072295475e40399a4629547618deb1d7600e461c425784ae34ec08f926904fa3b5476e844d177909f604181b884af047c2fe827d189d08c62cb85991f4505266798d3b0caa0524012850a845b125406e415587fa12142638230823f020c0aa85fd023e08fc6c183ea823f05542fe85e7023e0a8400c808300ce0ff436d91fd271a095c27a4155823e17ac00782a10032020c0aa823f00ce0ff498b91fd05ee1b8435783ef1a6e0a7c35d86b509820c3444a819a82ab047c2f38d41271a10d208fc1290bd6055468b8083023e3a8c11f411f8106055430d822d0ace168c3008769023e03720aac34f02aa0dec041941722620a6414f85eb0542020c98b8543056a4f3c00188d70fbd0dee041823e82ab0a6415080190b4e0554992434f82520d3c0338c27054200641bd86f4869f0a641a78083047e345c2039074869f1024041823f0bd60a8400c834e880f56342fe84cd0de90fae14c932487cb0ff409443df89521e121e8c8eb23fd0b7e00d8010858f0bf416f82e700d5070645b8884829b161426240ef891a122c00540b981720f3c1588f01135e0e841b18083233e225428c8c79047a089c72482c7059603bc30691cf1d16386c0fd8135029a0bc407b833902da35540e093d90c3a1cb46df915f0f4235b41cb8a5a879f218c0734351a1360d445e7439b9722059c1cd8bc101ba31bc59c439b972208245c98bc701ba151c0b385190782211a1b8c0c101cd0dbe17f8ea086bf241c0b34329893e1274005432589da440208bc1170c5106a608281a8863b160410d4199833218e40354319a4ca47a218bc2e1059a3c82164c2c9147a268418e8a3885930b244d2831713450b26191831914950ace98c8218854f378c70283bd1c1d0a46589900e845308a4035425d88de074a122c13100d507f695986c52369071627180dc835b00f448941aba666387a08fc53d104e047c0d641738eba086a0a0d27901b904ae9128b5b02822854095812506322df433281d917a904ae91281f5150a2d6c1bb8a15028205cc4cd80b501060cdc19a8baf048a146409592eb0a8505060fa9225150a2d6c1bb8c0d038a2ebc37c83250356285409288af0282020c11b8339181204ac0138b648357489454281731336146429481aa838b07d49128a8516b60ddc50a8143135609720b9d24101b904960a189ab00d5046e0b9832303f20dcc0a682a712020e6c36986d50f26087a059c6eb08a61d7c3574083824a1b1c09280b303fa020c30d82a10032150c08d85e10bce1af4164411b824a02cc30d82a10032046a092d225016617ac15081fd0106470411e80d30bae179c2f082370c360a7c00c860d04c204940a181c4851b10dc06941c5838a0a420fec35f0166178414683290b1608dc30d82a100320acc0fe842507f20f7a1afc0b3053e0a8400c82370652186c09483f908ce0ce2146c6bd0166162c2f0828c865302cc2f5922a852310e4761428d8166186c14f82a10032184421a41cf9b7e25ca092c1cf044903ce2358638816702cc92080b30036020c93c80f30b12083c34885e906de13d2079c0b30036020c09280b3244a17b4299823d24de07740f08073030e03cc74a8083114903ce44a8fe7051a0ec431d87f48167)) (q (ReplayFast.packedGroup 6 0x39c18a91831c761a2471f841d093e19fc275406380c60c2a03cc07908e5023e16c821480f300e414c8e5b24f2023c4eb402b8882456c22440018532489403c812305420004015839517320d8c2098bbf015a470407d87a50e761e8439681f9018206740ea8bc7111a059a091c2a100560e5403c803901a6023e0be926f049a077401387f480f300ac047800100560e545cc80390c1a002403c81231b9608f411b8d4f049e15ec1214123824651d412240fb87320e5c0ff898a80f3002409180af000200ac1ca8b990542255c56a8a9503fe1be499d80db0f3a03ec3b5807502c208fc03c812482c30024306857b277211943a58281222e164c2d6412580720a84306901d1f7616e41c283532026040c8074123800200ac1ca8b99007218340918125011e3a9c80e8fbb0b721f92047c395011d0496912803902462044015839504c20024306857b031639443a58161222e44fc0c2412380560e543068afd0246098400481250af6062c0b082ab180606120c5c0090af600ac1ca80010c1a08f411b8deb04863a0a0c2c60d0fc90496015839504c200045cc80390c1a3a9c80e88f32025048e091812482c300e4004802b072a0004306823d046e39141218fa0824700e4000802b072a2e640b08457024505860bf803924e20d74461802b072a000410280570fc20ce2092c039050e1872091ce5b159500ae14f82a1053200e49128b91082609344eb926f005605f40ee87f4822b050c1b84001822a0a8491291c101a6048c2849225007218340a180c1000239e473d86971cd9048e306829f0542489406991c10ce600e4091823704c2050c06080010016039c73c8e632236092c16d81211b5a399a091c03923dd045e01c88c2822b104c1f6824c820b04145cb922513fe03345a083230249041693c8bc4819b0414066836302560e845cb811513fe2d046378bdb030a2f1208aca6f019a04141d08b9701060c54095891116820e0443c8bdf0a520f840c59215004e0d84084cafd0fe904169128a6f168203340418315025604145cb838110f22f7c29483e1242a062c01387f515fa042490b898882132f8c5cb812b168200b42498bda820b0e84066c0cd244a29ba066cb41019a0ddc0fa40cd82562d0409b818f0245031e138826f1da1030e02d823e817f38d430a8e328127490404940998c2a152c2ba8cfe811f4894130408d80b64bec58a408b868e01da03fcffb0c2a3ff202dd241244a022c14e8261073501264038638806f031c061402f820a073a004c009028a419401b8049005e42140048145022900de004814520ca00bc76180371026421201bc02f058a00da017c009028a4194017804700b642140069071244a034c066916b2286023c8418fcf051216ec3e4844d07ca41aa02dc05b006e0024023814520ca00bc74993d1228606a4073808d0522421c24b84a9094641dc841907d0c5e14bc0dd81b109960aeca6c828503e1016e11e8008806f00240a294f520c9002601b8009210a0b7c8328083203601240269331059a36a47fb40498106406c0149330806f002484282df20ca020c80d8e431d860cbc7e79331009200a2004ce43001201fc7218f9f00b6045c2c08037005e026410b87510e2a02fc21886e300da11ac83e8c6d01cd02fe2c08e43006e026410b874d227245148384099822e013c0178e9327a2396c202407f822e02fc721802f0012013c03f8e9304464f44202809f050610ec48b8259057a0724151407f822e390c004804f017e00bc03f809f046e4f441419143021210ec15181c904b101fe2c08e43006e085c3a691390ea21c543a48009022e3f3c8978e43046e406c0b090710132370c8c783dd08c60a4c835807f07f205a483e4161805e040a004cec30656002205fc039210a02fc08bc11720c902fe01c90851c860a6405f85b70b7241c457e8fce817f00e4842860d16d23a44179408d905e039a017c2cf05aa3b0c01780e119a900be16a8ec3059e05147219085020e03fc0b080e7094200bc749822302121ef4046913c805f160416781451c860b54761804f01e20da458e8055017e00ba0b0c581059e0514721803705fa3a4c111950b0ea21c5416781451c8603c403f951102c10bf62c082cf028a390c078870d215e05860b08f9f046e406a16ac2cf028a390c05782df05e6002484242cf859e020c09342cfa0ca421408bd4f5022e4cc2149c44b089a5634835428985be419428c808320360a241be83df01cd0a26041901b06d200e404192b324de0a8c0f0807305260a245cc42c581060b1418f411784463a4a08acec310264192084c115210a0c1c08441158352390c01b804d0b020b3c407828325d20cec08a822304320af43a48ff7122e1ddc08b910320ed04562da8e43006e0452167c1a9047d0b16183810900930b7c8328ec3058a08e499880490b86406c1b482cd05c63fdc843875b0b1217d478f42c585be419472188ab143a3e7a15ec5810656027c02681a9125e390c02a810901e21c4a111c32b01e60cac073830905c20bb4167901b210e18c411193cd0c59088e170901b05da421c11192070e4a49d2111d1490ba2060c1d282230c3a0a8a111c183074a03cc0739149013e160413c82831f3e0af497c81bb20ca480c94894c91b8e390c3ac8222857b027c2e882bd20ca4894a5742bda106027c1dc84a90492) (q (ReplayFast.packedGroup 6 0x7c73042c380ce0b5a021c083008504fe2c5813f02520f4a136c4df075d02561368094854700e41db42a1a3720e1a002c49100090a1e14f838c84a300e48a841b78ad606da104c0390545060e2c0919505de486a04ec121095a018a040c1411581004e07880390106004c16d92250db213cc27688e1013a060c23189cf165a2d4c3358b508027004c143803901021b1c16a8292810348940a1828701060ae41438013010200e404186d905be03c414984ed0902178c11641838306078a040c03903de0a4a009c2870106489416f80390a66050c00982b92b2607bc240889504a1004e93781e1050e020c36c8533244a17942f682df00720ae46298209057a004c0409463138a225403582af025e090a143c083244a1b0c35a8143058e18c415042098bca1af41a482c3050e0822150c30905420afa039c03900e50c262c48010857f1624078803905121c220e7d1a3024906e601c856c81e3020c09481b881030e0415f86a90bda17940e7808101e10c1e5b6923b1af10c0e9838fe521ba19ec86942fda266049217bc079082504e609c806a85c7434c25290dc85bb037452a83ce847727bc5c280e68197010401040198032032a009c01304750a36009828c85b7004c59d4033803200ca16bc01305ed0406009810085ab004c16e42cf802635320f1c01303c50b1600984be83db00640f642538026094a04dc01301350af600983a281d3006407442038032080a0dbc019036d0aee00984048207004c08141a580260692157c013141d05660098158855b004c1be41af802606ba151c019078d0a8600c8622853b004c8d242218026088214bc0190d610a4e00989328523004c3884289803219f2142c01308e90a06009928884c3006416b41b5802606d212cc0130be5094600988a4849f004c23e424d80264b02125c0131735090e0098a7c844f004c90142238026257a10ac0130ad108360098aba841300646b841ff80323c7a0f8c0190de5073e00c8d888393004c49441bb80264f420d8c0130f35067600c8454831f004c6be418d80322a620c5c0132b050616009955c8307004c4a0417f803227820bcc01327c505ce00993ce82c3004c8ed415b8032140206bc01901ad049e009914281a7004c069412580260a8a08fc013127d0456009896481ff004c4a840f980262552078c0190ae10396009896081c3004c4ab40d180262602066c013132d0326009894c8187004c4ba4097802625f2049c01312f10236009898c80e3004c4ca406f802625a2034c01312f5016e009895880af004c4c940198032004e91280128043099c0b987ca8027490402d80211986485c00982af053a025c36291d3156e0642010d49f242e490495682090026016c03682af0d6e015c2cf802100d2228400e806e80d30a5c072897100d1008690b805b00260abc35b9241255a01b402b859f0d8a025ca4f820906b60d7404f83c903ce008443b88a080af016c201805680d3004c02d82af012e4ab490b86c5248208dc036829d257a1a4402b84ed04a2004c041805b01e2353c287824f00d20114184833905e22332034c0130106016c0788d4f0a1e23dc127405780260a84066949f24824ab426d8013053a0c544238167172203745e186fb29322b2a029c2ed205900de81c86152075004e061829700ae014c009803701a2013c03483f9255901a607f80710412563407c8a7f142646da01bc0c300ae016c104829701fe014c9928071053a083401b958d1f9203e45cc8a7f09b225c40ad8735269218b406481271596372c1a5949f031900de920829d0186351c106805700a601c414b932501fe05844b884ed01c209442f18dcb006e00c2029d21700264ab402b829d00b6014c2018b990249004e02b8209052e030c5c9854700d21ba433292730cba004c0d8809280d3015c3df82090a8e51f414e829701861a54034808d114603540d8854e80d308340bc8069060618c431693f5023d01a60bc82ad03ca0dfc663811480af4904061805b297e01a414e8297024e05fca3e92ad1a7a1a2c02b839b15960d8c408417f853a178c0bed225006105868ff958d07ce2282092d22501a904661af80dc820f0c5c69740f389da0942065c58913c20892052c001020901260798deb007a012405282df07ee032c72280090af6049464d829915fa38f2079c0790197032c0048049014a0b7c722861503ea1e341fb40cb8542002402480a505be391430a81f500120b7c722861507ee03fc08380cb046e384c11380f30306039c710804101f70b6488d40cb820e027c0278e25052e08fc90f92e90aca335c66c817f1c82190c06580fa814b01241b48e39014a391404180390b86389499882e3059a00a47238e210eb61624360863108361d840a38318814b38e402280490012174430a831b2362384c3d78283227202941fb921f0b6a21f2024c0091c2e046471c8045009239146a786150b722242024c36901063894a7a93310d460b8c16680291c8e3884026875b1c1a1ad4024929d19e1046608c82df1c89046670b8de10b720464004857b0c2a17644148753024a49140278e3b0d12048a08cc0091c2e16e430a8de11c8e0464989413d808a09ea08cc14505da0b6c07381191c4104962bd93b91ca237aa091d2f90a8503ee00480e705c20104a85874b222e1d443fe813d148a391c71c804f0012) (ReplayFast.packedGroup 6 0x660268e350086006471b8e31094e489401f8de911c61ec44048ba9017500fe0268e35244a00e4009828d25660bf200cc03f009a38d42c480f10512010c7188019091e18bc716403f807e38c402680431c6900fe01f804d1c6a162404f8e150d8601241319225033201da01fc04d1c6a162401f809f80e60b5a01fc04d1c6a38cc2bc8de9277e1ed438f803f1c2a09a43618048809b0ee4058809f009209c4687809f009209c41dc804c813f027c02285d10776385414d85b90181027e1dc806b0ba2389c0618dc104e20a6c024823f05064ba41a48e1f05b2057c5228e37013e38c2061c0b11c4e01ac06182b51c61030e713809f077e38da04fc09f1c4e03240618e2c81933374713857f00d62f2c3da87530c6a1b1402440c3892e4af4035409f9c66185403c812a809b389c026809f1c610136254848f00d638b40268cce813f38cc713809f00d64c3c17381370092070c03b409f831e568404f8fbf0279030613d8e328163389c4098de880b3073402c40a380d202b408280d12402027637d8cb0812712f459c4069a44a02b40498b9f00d22e940b384e1029e02743f987310162020204ec069174a024c5cf81670cae4964236809d03122e8405180dc813b03740ee8093173e059c0348ba50cae028c20b8ba080d301a45c88097024901a65c8829917462afc27981ef01262e7c034853702ce02b406980b501ba137c7648eee81272e440b380dd01262e9404e84ed229a11b406080ad0262138c06480c30e721fa425886410101030e06180c989da09da061c093174a037427180c1015a04c404e84ed229a030c040814327ee3ddc29481da818702b41d48b8306ce47da04ec09d01830814a258b90813b2e4427680dd02ce02745d288c109c60ce4001409d83de02b4040813709e6050c0b38093173e137c7bd8097174618547bc409789e60822049c4f30406043c1254081822a020459a8463244a2cbc51e8b2d165204540878b3116564d5c599846f0a36024c47084dd02ea07dc32b89c926fa053c05181d30fe61b7c39886e701ea05aa049cb2b18ce2ca2045c60901da08ac94d9133030a02ac8088fef0ab1020617b8b2a80f700ac34d402f813a0aa2007c02b005e020c19b833518ea1a4c9fd802f0056020c00785330da1003e017802b010631d4349922502861b2c354833710e2003c61f82dc805f00ac63e8c9703de09f4366400f805601ec00d858b222a003c36586d126ba0054283830d08b20a4a015c0930d2207f404585430c9a00bc06b808b030e00ac040869109e613bc03d8c3f045208fc1198b14805f0a5c325864d012600bc30f407b80360f32017c147024900ae04b82450c9a024c345809702b6187c348802b04720bea015c093012e187c353868b044a4b44045802f00560a4a017c093244a025c30f86a70c9a1a2c0ad822525a2022c03d81730e6e00bc224409781261a4434581d9244a050c045864d0c9605fc0098fb301264b44345817301824f0440e844902422b2a049c5430117022c36292250a660642045c5330c9a192c045817f0a52551c04b8081018604d4049922502861b0433980c90d223dec7bc8f65013316dc04c40c98c96193404584cf0a6605fc37781d90525030e325864d0116133c0bf85330539025e04b853300dd025e325864d011605fc2998b450c9a192c0458533099e118c5a640938a66059c3628cd30a664894056808109be025c04983750a662a7a04bc5290a66136c061409389b60204049809706e614cc294816709be030e04586ef0d8a192c9128367173e076c26a85bf2561025e91285330159024e26d808b0dde0cdc34c408b8d6e1b1432d91b50d6e121433186c5012619340c695950c960fcc2e684792aae061c045861f0cb61b0404092250a66025c164890501860dd438740c393922ccc4f784df1ed9025e0698457019d024e9128ab68117489421e864d0d6e12140c686630cb6565436280810c96489455b83f30482173412a847901160ddc16480fc811701dc549834101f2022c5558ac3158a036c0a881750e7a0524401853e8103087c040861f0a8614cc06e40818282192c326817f099e04ac04b8141244a020428c82210c9a192c0bf8013043e1b3c0138363028e133c095822f0dde08ec37d839d0f3a1dac07380c9019a047c8ef8d9d0646087412081e30d2215140ee81df2af60c4c049811b0185039e326864b02fe133c06e8c67042502060a0864b0c9a133c095817f0102025e24d80968103090c040864b0c9a051c267812b045e05fc91281f924221e943ce873b0ed6069c0668d9d0482050c0e480e7034247e401381712af6024a0d3c2430c961934267812b0df605fc11d8463054a069c15742a5816a2b8a121c64b0c9a133c0bf92250485020611d8141244a020421e8a5e810308ec1b9837701010a5e325864d099e091211dc0dd18ce2cf210fc6b7043e55ac59e421f843e1e3c3ce86a90d7205049128133044208ec0958311241d087e32680d70d4a1a9c35486b90d6e1a740a09225028608ec18880e7062e087c1a282a506360c64348854503be08cc14b431b949e277a18cc143058d08ee0a1823a862f27940978a5886230d941b98a58843f087c9438a8280330064009430d807235620dbc55d036d056601c81588617020c64042ef80721b3a16dc0390d910b5e01c8760803f)))) (q (q (ReplayFast.packedGroup 6 0xab40354017800e40a4002800d014a1854815861704723e4c3ff87dd05023aa4035832d1ca21d24895801709b626dc12c80e1089607ec6fe801902de2b44260941720462ab456784990641005e30a902b000613e4107902c801b08e4814800d2056185400b87ff1f263b84085881b1d5244e402381bb05f23ef200bc017001b00e409483fd061208e47c98019001a0b140094019a042017c01c87ff20523aa400c8fbd1d7e503c15b81f508c64cb200cc2c10025005e814902b0c2a1ffc0858ea9008e005c55c82710352049c807806b0aa22bfc11c80411fda03ec7c940178c2a005c035940d0e9a01f43a5401782163aa430a81a91f7a0be42dc8825248a445c8108ee10586351c7c94007800a00640108007002e040c01b8a49002e10b401b804b2492012201bc01700060fec0428037085a00f475a8eab1d6618548c18043103500f6155810b0e9240c401e912b0c1a08e47cc8dfd2276112c27084dd055d0126001804b060e0c0c155810b0e9e4164415803b084201ac6d48ff0806f0fec001804b22160c1c0ae82ab0216059c3a4823909c244ac89d8f98802f012c00b834d060e40f4139803e802f000c2a1843b038a059a003c0050032001c00b903902163ab408e813f006e0124091869a80932b5c5fd4017800a0064081801700920014025811d17f61a6c86285428093005c001842d014a021401e91650216206c7598043a2720be474680ab0b9a010c623812a8087127c243806b033a3aba01ec13f230e3ad43f285b50b7200f47e14017827e18548c38eb504720aac7cc87492256005c2168003027e144c30a82391f323ad4155874922561d4438e87790c1e16040da9031227632bc6fe84b901be118c1ab833f017a02440c98148802f005c03884631bfa2f1c1fd9030807b02ac62381f4800f04fc0038273007a461c30a91650472205c740912b1ed23aac1fd80a4807b001c133804b007a163404c8fc306f2049a01ec271028a099c0018581009600f430a854b10421d4c97b806b008213e410c8fc702a60ae201ecfc3003606ea003c003007a00fc75a800720b2006c06e83f1094a30640354007807a16040039144807f16040d640078b02208c414912f0ea6503410b806b000e4eac2269030807b1854180919080770bb401d40218036243a00cc005027e006481d8021007a0194142403d827e06d4819813f20ae4b4448784311d6e00f4967855f007e19cc06c8087285100fe09f8f9b07fe4b4482b857b121e4b3c27a84310abe12d4a0b8eb7010e44ec01e82b28043001409f8019207600fc0da8005027e08e47cd9033000a012c9248020807f00140428239000a04fc1fd903320ae000c00c903b00963e6c010858d007e01ac0208043089637f43e0912b0ea6205c8ab886d020e19cc949404380d601042c68f9b2066415c001857b07aa438c8298eb7032e010c822817b207e3fcc0138210808716348718eb720663e6c02f83ab0c5e1c9c6e984831f8a36ac0868382807f04fc7cd804b241210b46d490531fe605ec82292ab083e0672010c005027e415c001857b0096007c22d84f9163201ac40b912b0ee6411405b92af22050066002813f003200841fd803f089a40ca010c005003208e40da813f1f36415c20590331ed21f048958753102e21b4339845b0b1a008420a91572526041a01fc13f20ae08e47cd85990af60fec8198f69180a44ac13c88170b5a18340e74021827e010401e806b1d6e06a434f4019800a04fc20592d1003e006409f806b05da0ffc82b857b122a1d243a7912b0fb620ac01090330eaa07a48224021827e3da411c8f9a80330ffc0258101050218cc0309562800b006471382df1c6a38cc002803f009e010a002c0050042006471382df1c6a38cc1dd8043821637a201fc06b000a008400c8e2705be38d47198615007e16dc7158aff0206387c6e0808e807f006471382df1c6a38cc30a85750baa20a43a987e5281a24549ac8de9071238dc3448e28807712ac0c14021807637a400283b50032389c16f829b1c6a38542dc8041004238cc30a91cd05b207d470f83db04890086020812d0032389c16f8e350b02385410080208077006471382df1c6a38542dc8e330c2a1f92002c0431c6e006471382df1c6a00fc715803b1c620124147827100d600142d98e2c8087006471382df1c6a00fc715804900860a3c03540438032389c16f803b007e010c71a8e330aea38ac024804d1c2a213c0d5826a809b06cc0b04043888e4824103403f8092006471382df1c6a00fc0358051008610c46f482751c6615d430a85db10521d4c6d4833d1c3d010e01d80191c4e0b7c90486d0807f012401d812d0032389c16f8e35007e10c402c8de8807f040c103403b8032389c16f8e35007e4be46f48e330aea1854021806b007601340248275032a02542b08e151c5602ac2e6842d085214c4056404d8d8a00fa021c0431f560122021c0191c4e00fc2c6805107aa38ac2738e1f25f237a416f8e3505a60ef201fc0191c4e0b7c71a8e37007e10ec0368177002e000c7198615100100fe01f80191c4e01440218da90541010e6f4803d0032389c16f8dc11c6a38dc2be821b017e443a01fce3700d600fc00c8e2705be38d421d806d02f2000c02484a50c8d00fe6f4806b1c6e006471382df1c6a08041de8e2b085a02dc716849901b9) (q (ReplayFast.packedGroup 6 0xc1c1de803b21720f5486940418042000c094814d08b60fec01780cb1fc2555415d400980060ac40108129002e116c014801f000a0fec017814d0096002406e402f8cf2185425d90b28013002486c83bd1a963bb4065843b03763f82002c0030042005c094845b003e00a4158867f02ca00bc194800505c60ef491d843b02cd00be00180170cfe0084094801f07f619ec85a80290082053415882e907b2043408981110e92433c07187790c7608e47d78c9d1909007e158801f0cf619fc1a88b132155007e158801f0cf24cc4851401f85620d44589909e802f000c1588021084d002686c90b91a96126405b90c2800b19ec33f9111065242f405b90dc800701d40c3806b004204a400480030422041c1768027003d000e001807516260012004c021025200bc0048075002e0012004c02f00ea001400182490f6a1d4c0c3806b0c6a0114589800902a643ca022c02f030e008403a80052a5e0e4a017c0030c2a0162003d27510dd000e03a8021000e00140018489077204a4965904514d24b2c03a8005028606fc4098eae805301ac00581390cf63de2010c02f07fe00840148533088500a6010823d005e0ff41ff8045011e0124a7a93311022115c16080ab0382050c0144049847a01d400283ff004200bc1fe84490472012446c80c71d7641741e190668093396402980850e9244ac03c846309e646d41114045808a008401783ff1f5602342244045804208f4022804929ea4cc403e86c3011621aa03ecdab05c20482024c04500420ffc84a823d07fa01d4002808b1cb20aa402982170e9208e4895804900fe0b3403c846301fd01261ff8021005e112436283ff047200bc11e8075000a02241fe858f00a613cc2768481137e01f45748049010e1dea045c02f047a02241fe808b03de004c4e293ad035d01161ff802f00420ff416080130a4d0086010802f07fa011431c81bd037e524c047c30900b501160478091005e10fc11e83fd00ea08e404a80051b1a01ac022933115f620bc17390ed0c2a1b1400f4095805e10fc11c83fd07fe025499882b10d8a00a204ac231012a185425b8f4d1dfe3d2c88f8788812b42447ab908d1f5201043c44091805e0ff40489492811f00bc1fe808f086e10fc048d2f30025023e11e802f07fa0ffc03a8e590042524c11c92bd01224edc99887ab011e44ac04a82e1066502567b38f691eb90246002908f211611347d38f551bfa4c64995408f9f320b84781402181420082046c3fd011600fc94c8012811710cc9594087a75a06dc0ff4085842e394463890951f563aea03ec2cb0c2a0e9a03cd5090c2a422c6fe8fa6805f08f4279817d005e1b642f1402f81ba05f427982cf07fa0ffc2f1820b256646d47d586c523e600bc1608257057200548a0806e80ef1624009860904c1011e2d3853b008d01b6299811880cf04bc37d88dc804704d419184df00450196470808112d64cfa031cb4904da2d2a030d2250a6614a428c80dd178602b40ba81670262000414381fc80bf02b406e81371671000600080a280bb0004045405b80020b5202cc0010255015600082bc80a700040fa405180024d1a027c001052501360008bba80930004127404780020612021c001177100fe0008124807b000450d40398002298a01bc001182500d600089f0804b00045da401d80022a2a00cc00117f500560008b4c801b07bc0ac400787220012000c29f0c1a02941228133022e0a6417b8001244a001c02e800d05b60bbc2a3802703be1aca006c19b244a01dc08b85030a3214a42118019244a045c281824500f204cc01c8363156e0c349e283db1a7e10f40344007805650e2000c09705ee045c28182450266000416d82ef004e001c0068c47002a442c2f18031046e08f43f88338801b535c3fa4007969e000691282f70336045c281824500f204cc01c829900020d8c529830d01524f141ed80a706ea01a2000c2f70322001c08e80070d8a0bdc0cd807900720a64000823f028600346d683d102ee100a003c0010d8a15ec17b81170a06091403c860d046e08f419c82f1000e311c6d6802521762d940ab90e50a5211fc00e81a503a2111478d401da1ca00746f292d3223500767458e891cc600d47424007807218340034019948601a2006cdab00c60b940904007818a3a2c1d9400185ee00040068019003a08f410a8039000d007600e800d0796000200ec037003300740008019053e14dc98080f2803300e400c829905e6007408b803d252a140c12d403d8a06513a00ec00d047a00e414c819b0c1a007402d803d01ee39743f2803f0b72393c2ef8e18807b00e43068ef51be62da42dc85b7089e3a6200ec29f015a0ea4034800d047a045c01c82990002066c18a8d9f05e60bac1208afd072e1e743cf876b0eca010c05a82351be63b7c07a8167048a20742f8801d04fe2c1c2268ed7064a435c2a18fab0079010e0728d9d011900f6139825f02c637ca01bc0d300da14da00cc0391b3d003608e800c802f415c4098eb4801b00040bb80390812100c1828324800f0c941324005800e001400b800d0032019c14087dd00d63aa45f4826f201e1b0c029922504a50066006817304723e4c81480a50c2a40ac00c80219032396c9e04017800a04740028007205200343ff801700aa019c81080210e9244ac419844b04b10086728940d1d52) (ReplayFast.packedGroup 5 0x5607b816928a648fc0d840099c1205e407b8e74800b001400092250286000c00680dd01d610240288350800b000491285432346000c362819108124802000d22501a600042a081f3244a02b400680dd000a00acab582470d920f843548b87075a2ce2002c001244a050c056838f01ba082c03481670a82077c0ee81f309b6000c00685e300d60024002818924a20f8423680270c7a1acc32884c31a6a4cfc5fa4005841601a42388004801321e428d806f1cee03dc705400580ae2fcc5fc802d1695000600f85470a52146426d800d244a01b400084ed09e6002400a85e3000900569128143001602b40c580dd0b8e00841b1820d003200c414a8023002a2d2c0378b230bba2be2011c64105a22fe490e8b8c804300648da4009800213cc2769225015a062c2a3806d02ce07940a585290a32037426d80030c7a1b140c88021236a0c540b687290e561fac3f384b30772100c1eb806306da008c0eb8009285e2e2a011c1eb06dd00860a181e50bc6005c0c0806b05fe474a00fc5470a52146406e9225015a059c0368143000213b4279801f0c7a1b140108069033e2d2c47094731691008600f85470d8a0a1c8da401f800213cc27692250286151c03681670a52146426d8003001a006401885e30b8e0a548f985cb0275006691281430016059c06e80ad062a00142e383a10d96064434e80090c822d2c5a4817504b90026470836d171900160b380dd244a02b4034801716b20d8c1e0940b0df60062000d225028602b40c5854700da059c294851901ba003400284ef015a029459c8bc717861bdc193864102ea21ec035800106622dca002c0dd015a029459c8bc317820014011851f0b7a53640348b8703ce075a002c0dd014a017c5e18bc108de068a001c009004248940a180030cc20fec0e580048007002401091a30796008403d85e30005002600482390e4e468c0278671007d0026004804f00c214a411c8671244a243c04d823d049a01b406e800b0126564c23f80b91671002611e854703c24acc0b99225001a007c1f091e1269e1cdc004401f80560bd2006c00d003e03c404186d9002608e401f867122c244cc94c86a70b9a02ca006c0830db200342a38013085e55ac15f81b900b61af402a805d253218243a3401f810600342a381e10026007c015800f08a20c2c22f401f81061b6400682df01e2004c00f8589007e08fc94c822b11da2714116401f802600342a3801f04a20a8a00fc39f22660152006c00d04f9005e06e8167015a04c40348367078200640388b8f0139002622e804e800b000c01081290562005c22d8029003e012c1fd8005005e436400483c50082))) (q (ReplayFast.packedGroup 4 0x1ae40138e5926ea13d41ac8109182e001c92a84850fa6194417888ad0ab20c54005800900b200344f789eb176254c45d6400d80b24cfc50b8067150d002e470933f010100260058143044200244f78137026a4cfc4d6400b8442002c99f8035004a00e40218d348017013401b803d1a6a0072004c28b0442068c2308009267e071c30a8f04801308844f68bb70dee441ca33917510820754a768a60800b000c000926f08f649e491280130d7a0014074860900a900161c086bd0bda1794009808303be077402a8033253218242cf81f102aa01cc6864003800249bc0f0853324f2000c36883b100260d0c023845e8007003c000926f03ba11ec299801b24ea217c00180050d5249748e48077243d0016000801b0a66003c42f800308f6489493c814324de07840ef8221000a17b422092510d9e3ecc93080a111b6117c3c58009044e371a004c63d0d66136c18782c7138a019411484ed16790016007885f01ae1b3c03b803e8007112422180130bda004422981ec8003489400091a30e4e150c2a4851903ba0014001802b0b1a1b14327863123a6005a001c005000248940a185430a321c9c8d18003001a02b403480dd00da059c0058009001e2d6400b400b80de015c19188788013002c00480ef06c6146400a8e0729b202dc6528291054d) (q (ReplayFast.packedGroup 2 0x2cf403389f8801300049128143003614cc00284490882028493781e108f600249a7871926be22543c5845e8013000423d800709da14cc1239225000649e4013800908d20352004c3151b4d001e000801b0a66001422480af08820284001836324de077423d84db244a49e4110842b0702089c9e0863d0056) (ReplayFast.packedGroup 1 0x400d8533000a1124057800306c611ec26d9279244a001c12384ed001201644288b9514d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36152 : (runProg 6 (evenMask 217) (s36152,get4 s36152 0) p36152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h76 h84 h86 h88 h90 h104 h106 h112 h116 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z7604,(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R (R Z5019 u36 36) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5823,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2846 127),Z6737,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4070 u76 76),Z7726,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),Z5167,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z6083,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3092,Z6920,Z3092,Z3092⟩⟩,⟨⟨(R u88 Z385 88),Z4534,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1371,(R Z5457 u106 106),Z1371,Z1371⟩,⟨Z2319,(R Z6338 u116 116),Z2319,Z2319⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4859 u36 36) u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5653 u36 36),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6571,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3569,Z7169,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3800,Z7643,(R u65 Z26 65)⟩,⟨Z935,(R Z5075 u86 86),Z935,Z935⟩,⟨Z1911,Z5954,Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z6807,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4254 u86 86),Z7761,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2150,Z6130,Z2150,Z2150⟩,⟨(R u63 Z3140 63),Z6960,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4612 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R (R Z5522 u36 36) u90 90),Z1404,Z1404⟩,⟨(R (R (R Z2372 u38 38) u48 48) u62 62),(R Z6439 u116 116),(R (R (R Z2372 u38 38) u48 48) u62 62),(R (R (R Z2372 u38 38) u48 48) u62 62)⟩,⟨Z3397,Z7105,Z3397,Z3397⟩⟩,⟨⟨Z694,(R (R Z4907 u76 76) u90 90),Z694,Z694⟩,⟨(R u88 Z1643 88),(R Z5720 u38 38),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2633 113),Z6614,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,Z7351,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3863,Z7674,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1023,(R (R Z5106 u38 38) u90 90),Z1023,Z1023⟩,⟨(R Z1971 u104 104),Z6006,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2981,Z6835,Z2981,Z2981⟩⟩,⟨⟨(R Z273 u38 38),(R Z4314 u90 90),Z7833,(R Z273 u38 38)⟩,⟨Z1280,(R (R Z5366 u86 86) u106 106),Z1280,Z1280⟩,⟨Z2217,Z6167,Z2217,Z2217⟩,⟨(R u126 Z3220 126),Z6988,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4749 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1465,(R (R Z5548 u36 36) u90 90),Z1465,Z1465⟩,⟨(R u112 Z2493 112),Z6491,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3463,Z7123,Z3463,Z3463⟩⟩,⟨⟨Z716,(R (R Z4957 u38 38) u76 76),Z716,Z716⟩,⟨(R Z1736 u36 36),(R (R Z5755 u36 36) u38 38),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2732 113),Z6675,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,Z7429,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,Z7692,(R u65 Z115 65)⟩,⟨Z1075,Z5142,Z1075,Z1075⟩,⟨(R Z2029 u111 111),Z6042,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3049 127),Z6883,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4416 u90 90),(R Z7852 u116 116),(R u79 Z328 79)⟩,⟨(R u18 Z1302 18),(R (R Z5388 u38 38) u86 86),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2252,Z6290,Z2252,Z2252⟩,⟨(R u63 Z3241 63),Z7015,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z579,(R Z4804 u38 38),Z579,Z579⟩,⟨Z1499,(R Z5574 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2528 113),Z6535,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,Z7144,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z744 79),(R Z4989 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,(R Z5781 u36 36),Z1796,Z1796⟩,⟨(R u126 Z2781 126),Z6711,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3703,(R Z7480 u116 116),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3746,Z7629,(R u1 Z8 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R Z5024 u38 38) u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5840 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z6743,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4086 u38 38) u76 76),Z7732,(R u84 Z183 84)⟩,⟨(R u88 Z1162 88),Z5178,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2138,(R Z6091 u116 116),Z2138,Z2138⟩,⟨Z3097,Z6931,Z3097,Z3097⟩⟩,⟨⟨(R u88 Z396 88),(R Z4558 u36 36),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1387,(R (R Z5474 u38 38) u106 106),Z1387,Z1387⟩,⟨Z2330,Z6346,Z2330,Z2330⟩,⟨Z3324,Z7069,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),(R Z4865 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5673 u38 38) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z6586,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3577,Z7296,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3817,(R Z7649 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5079 u38 38) u86 86),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1922,Z5966,Z1922,Z1922⟩,⟨(R u49 Z2932 49),Z6820,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4263 u86 86),(R Z7766 u116 116),(R u65 Z238 65)⟩,⟨Z1238,(R Z5340 u86 86),Z1238,Z1238⟩,⟨Z2154,Z6138,Z2154,Z2154⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6972,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4626,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R (R Z5532 u36 36) u90 90),Z1413,Z1413⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6447,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3432,Z7109,Z3432,Z3432⟩⟩,⟨⟨Z702,(R (R Z4912 u38 38) u76 76),Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5726,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2645 u116 116),Z6622,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3620,Z7360,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7678,(R u65 Z63 65)⟩,⟨Z1037,(R Z5113 u90 90),Z1037,Z1037⟩,⟨(R Z1976 u104 104),Z6014,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2991 u62 62),Z6842,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z286,Z4326,Z7838,Z286⟩,⟨(R Z1286 u90 90),(R Z5371 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2224,Z6250,Z2224,Z2224⟩,⟨(R (R u126 Z3224 126) u128 128),Z6995,(R (R u126 Z3224 126) u128 128),(R (R u126 Z3224 126) u128 128)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4758 u36 36),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1478,(R (R Z5553 u38 38) u90 90),Z1478,Z1478⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z6499,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,⟨Z3488,Z7127,Z3488,Z3488⟩⟩,⟨⟨Z720,(R (R Z4968 u76 76) u90 90),Z720,Z720⟩,⟨Z1754,(R (R Z5761 u36 36) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2743 113),Z6683,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,Z7434,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4010 u36 36),Z7696,(R u65 Z126 65)⟩,⟨Z1084,(R Z5149 u36 36),Z1084,Z1084⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6054,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3057 127),Z6889,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4470,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u18 Z1306 18),(R (R Z5401 u86 86) u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z2267 u36 36) u48 48),Z6306,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u127 Z3253 127),Z7025,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z585,(R (R Z4817 u38 38) u90 90),Z585,Z585⟩,⟨Z1503,(R Z5589 u38 38),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6547,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3534,Z7150,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5003 u38 38) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1800,(R Z5794 u38 38),Z1800,Z1800⟩,⟨Z2791,Z6719,Z2791,Z2791⟩,⟨Z3710,Z7488,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3763,Z7634,(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5030 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),Z5855,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2865 40),Z6747,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4127 u86 86),Z7746,(R u1 Z199 1)⟩,⟨Z1174,(R Z5315 u86 86),Z1174,Z1174⟩,⟨Z2142,Z6098,Z2142,Z2142⟩,⟨Z3113,Z6936,Z3113,Z3113⟩⟩,⟨⟨(R u1 Z414 1),(R Z4578 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z5509 u90 90),Z1392,Z1392⟩,⟨(R Z2343 u111 111),Z6407,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3351,Z7080,Z3351,Z3351⟩⟩,⟨⟨Z676,(R Z4870 u38 38),Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5708 u36 36) u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6594,Z2594,Z2594⟩,⟨Z3591,Z7332,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3842,(R Z7657 u116 116),Z35⟩,⟨(R u84 Z951 84),(R Z5085 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R u113 Z2947 113),Z6825,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z250,(R Z4271 u86 86),Z7785,Z250⟩,⟨Z1247,(R (R Z5345 u86 86) u106 106),Z1247,Z1247⟩,⟨Z2159,Z6151,Z2159,Z2159⟩,⟨(R u127 Z3165 127),Z6977,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z472,Z4722,Z472,Z472⟩,⟨(R u84 Z1425 84),(R Z5536 u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2384 126),Z6458,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3439,Z7114,Z3439,Z3439⟩⟩,⟨⟨Z706,(R (R (R Z4938 u76 76) u86 86) u90 90),Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5736 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6659,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3637,Z7397,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R Z7682 u116 116),(R u65 Z70 65)⟩,⟨(R Z1049 u17 17),Z5125,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2003,Z6022,Z2003,Z2003⟩,⟨Z3018,Z6862,Z3018,Z3018⟩⟩,⟨⟨(R Z296 u86 86),Z4346,Z7842,(R Z296 u86 86)⟩,⟨Z1292,(R (R Z5376 u36 36) u86 86),Z1292,Z1292⟩,⟨(R Z2236 u111 111),Z6259,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R u126 Z3229 126) u128 128),Z6999,(R (R u126 Z3229 126) u128 128),(R (R u126 Z3229 126) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4785 u86 86) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R (R Z5559 u90 90) u106 106),Z1482,Z1482⟩,⟨(R u49 Z2514 49),Z6518,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,Z7132,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4972 u76 76) u90 90) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1761,(R (R Z5768 u36 36) u106 106),Z1761,Z1761⟩,⟨Z2753,Z6695,Z2753,Z2753⟩,⟨Z3690,Z7442,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4022 u106 106),(R Z7709 u116 116),(R u65 Z130 65)⟩,⟨(R u18 Z1094 18),(R Z5155 u36 36),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2104,Z6063,Z2104,Z2104⟩,⟨Z3068,Z6893,Z3068,Z3068⟩⟩,⟨⟨Z353,Z4506,Z353,Z353⟩,⟨Z1341,(R Z5415 u86 86),Z1341,Z1341⟩,⟨Z2276,Z6315,Z2276,Z2276⟩,⟨(R u127 Z3259 127),Z7030,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z618,(R Z4824 u90 90),Z618,Z618⟩,⟨Z1511,Z5606,Z1511,Z1511⟩,⟨(R u113 Z2540 113),Z6555,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3540,(R Z7160 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5009 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1813,(R (R Z5800 u38 38) u106 106),Z1813,Z1813⟩,⟨Z2806,Z6727,Z2806,Z2806⟩,⟨Z3722,(R Z7575 u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,Z7639,(R u65 Z22 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5042 u76 76),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1900,Z5915,Z1900,Z1900⟩,⟨(R Z2881 u24 24),(R Z6790 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),Z4146,Z7757,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5328 u86 86) u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2146,Z6111,Z2146,Z2146⟩,⟨(R (R Z3122 u116 116) u128 128),(R Z6943 u116 116),(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4596 u38 38) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R (R Z5514 u90 90) u106 106),Z1397,Z1397⟩,⟨Z2348,Z6418,Z2348,Z2348⟩,⟨Z3372,Z7097,Z3372,Z3372⟩⟩,⟨⟨Z690,Z4877,Z690,Z690⟩,⟨(R Z1628 u24 24),(R Z5715 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),Z6606,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,(R Z7340 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z7664 u116 116),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5102 u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1967,Z5994,Z1967,Z1967⟩,⟨(R u113 Z2956 113),Z6829,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4290 u86 86),(R Z7809 u116 116),(R Z269 u38 38)⟩,⟨(R Z1259 u17 17),(R (R Z5353 u36 36) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2198,(R Z6159 u116 116),Z2198,Z2198⟩,⟨(R u126 Z3210 126),Z6981,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z480,(R Z4738 u76 76),Z480,Z480⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5542 u36 36) u38 38) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2394 126),(R Z6482 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,Z7118,Z3454,Z3454⟩⟩,⟨⟨Z711,(R (R (R Z4943 u38 38) u76 76) u86 86),Z711,Z711⟩,⟨Z1712,Z5744,Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z6667,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,Z7422,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3978,(R Z7686 u116 116),(R u1 Z90 1)⟩,⟨(R Z1070 u86 86),(R Z5131 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6030,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3025 63),Z6873,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,(R Z4374 u90 90),(R Z7847 u116 116),Z300⟩,⟨(R u18 Z1296 18),(R (R (R Z5383 u38 38) u86 86) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2241 u111 111),Z6275,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3235 63),Z7007,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4790 u38 38) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1494,(R (R Z5567 u90 90) u106 106),Z1494,Z1494⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6527,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3505,Z7136,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z739 15),(R Z4980 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1786 u36 36),(R Z5774 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2776 u38 38),(R Z6703 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3696,Z7459,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z152,Z4042,Z7721,Z152⟩,⟨Z1129,(R Z5162 u38 38),Z1129,Z1129⟩,⟨Z2109,Z6071,Z2109,Z2109⟩,⟨Z3086,(R Z6898 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u40 Z371 40),Z4522,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1364,(R (R Z5422 u38 38) u90 90),Z1364,Z1364⟩,⟨Z2300,Z6330,Z2300,Z2300⟩,⟨(R u63 Z3271 63),Z7036,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z643,(R Z4842 u106 106),Z643,Z643⟩,⟨Z1529,(R Z5619 u38 38),Z1529,Z1529⟩,⟨(R u49 Z2544 49),Z6563,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3557,(R Z7164 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1846,(R Z5809 u38 38),Z1846,Z1846⟩,⟨(R u127 Z2834 127),Z6732,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3727,Z7587,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7611,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R (R Z5021 u38 38) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5826,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2847 127),Z6738,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4074 u76 76),(R Z7727 u116 116),(R u84 Z173 84)⟩,⟨(R u88 Z1156 88),(R Z5173 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),Z6086,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3094,Z6921,Z3094,Z3094⟩⟩,⟨⟨Z390,Z4544,Z390,Z390⟩,⟨Z1381,(R (R Z5464 u36 36) u38 38),Z1381,Z1381⟩,⟨Z2326,(R Z6339 u116 116),Z2326,Z2326⟩,⟨Z3320,(R Z7065 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4861 u36 36) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1553,(R Z5654 u38 38),Z1553,Z1553⟩,⟨(R u49 Z2549 49),Z6578,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,(R Z7170 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3810,Z7646,(R u65 Z27 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z5076 u86 86),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z1918,Z5955,Z1918,Z1918⟩,⟨(R u49 Z2921 49),Z6817,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4258 u86 86) u90 90),Z7762,(R u65 Z232 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5335 u86 86) u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2151,Z6131,Z2151,Z2151⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6969,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4614 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R (R Z5523 u38 38) u90 90),Z1406,Z1406⟩,⟨(R (R Z2373 u38 38) u62 62),Z6442,(R (R Z2373 u38 38) u62 62),(R (R Z2373 u38 38) u62 62)⟩,⟨Z3417,Z7106,Z3417,Z3417⟩⟩,⟨⟨Z695,(R Z4908 u76 76),Z695,Z695⟩,⟨(R u88 Z1646 88),(R Z5722 u38 38),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2634 113),Z6615,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3617,Z7353,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7675 u116 116),(R u1 Z44 1)⟩,⟨Z1025,(R (R Z5108 u90 90) u106 106),Z1025,Z1025⟩,⟨(R Z1972 u104 104),Z6007,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2988 u62 62),(R Z6836 u116 116),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z275,(R Z4315 u90 90),(R Z7834 u116 116),Z275⟩,⟨(R Z1282 u90 90),(R Z5367 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2218,Z6234,Z2218,Z2218⟩,⟨(R u126 Z3221 126),(R Z6989 u116 116),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4752 u86 86),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1469,(R (R Z5549 u36 36) u90 90),Z1469,Z1469⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z6494,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,⟨Z3464,Z7124,Z3464,Z3464⟩⟩,⟨⟨Z717,(R (R Z4959 u76 76) u106 106),Z717,Z717⟩,⟨(R Z1737 u38 38),(R (R Z5756 u36 36) u38 38),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6678 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,(R Z7431 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,Z7693,(R u65 Z116 65)⟩,⟨(R u18 Z1081 18),Z5145,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u40 Z2040 40),Z6043,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3050 127),Z6885,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4422,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1303 18),(R (R Z5390 u86 86) u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2258,Z6291,Z2258,Z2258⟩,⟨(R u63 Z3242 63),Z7022,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z580,(R Z4806 u106 106),Z580,Z580⟩,⟨Z1500,(R Z5575 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2529 113),Z6538,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3527,Z7146,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4993 u38 38) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1797,(R Z5786 u36 36),Z1797,Z1797⟩,⟨Z2782,Z6713,Z2782,Z2782⟩,⟨Z3704,Z7482,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R Z7631 u116 116),(R u1 Z9 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z5026 u38 38) u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1871,(R Z5844 u106 106),Z1871,Z1871⟩,⟨Z2855,Z6744,Z2855,Z2855⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4088 u38 38) u76 76),(R Z7738 u116 116),(R u84 Z186 84)⟩,⟨(R u88 Z1165 88),Z5190,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2139,Z6094,Z2139,Z2139⟩,⟨Z3100,Z6933,Z3100,Z3100⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4564 u36 36) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1388,(R Z5488 u106 106),Z1388,Z1388⟩,⟨Z2338,Z6347,Z2338,Z2338⟩,⟨Z3325,Z7070,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),(R Z4866 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5674 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z6587,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3579,Z7305,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7650,(R u65 Z31 65)⟩,⟨(R u84 Z948 84),(R Z5080 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,Z5970,Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z6821,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4266 u86 86),(R Z7767 u116 116),(R u65 Z239 65)⟩,⟨Z1239,(R Z5341 u86 86),Z1239,Z1239⟩,⟨Z2155,Z6139,Z2155,Z2155⟩,⟨(R u127 Z3162 127),Z6973,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,Z4642,Z455,Z455⟩,⟨(R Z1415 u20 20),(R (R Z5533 u38 38) u90 90),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u112 Z2378 112),Z6450,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3433,Z7110,Z3433,Z3433⟩⟩,⟨⟨Z703,(R Z4918 u76 76),Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5727,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2668 u36 36),Z6623,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3632,Z7361,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R Z7679 u116 116),(R u65 Z65 65)⟩,⟨Z1038,Z5116,Z1038,Z1038⟩,⟨Z1977,Z6015,Z1977,Z1977⟩,⟨(R u126 Z2992 126),Z6847,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z288,(R Z4334 u38 38),Z7839,Z288⟩,⟨Z1287,(R (R (R Z5373 u36 36) u38 38) u86 86),Z1287,Z1287⟩,⟨Z2225,Z6254,Z2225,Z2225⟩,⟨(R (R u126 Z3225 126) u128 128),Z6996,(R (R u126 Z3225 126) u128 128),(R (R u126 Z3225 126) u128 128)⟩⟩,⟨⟨Z512,(R Z4759 u38 38),Z512,Z512⟩,⟨Z1479,(R (R Z5554 u38 38) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z6503,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,Z7128,Z3489,Z3489⟩⟩,⟨⟨Z721,(R (R (R Z4969 u36 36) u76 76) u90 90),Z721,Z721⟩,⟨Z1757,(R Z5762 u36 36),Z1757,Z1757⟩,⟨(R u113 Z2744 113),Z6687,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,Z7439,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4014 u38 38),(R Z7702 u116 116),(R u65 Z127 65)⟩,⟨Z1085,(R (R Z5150 u36 36) u106 106),Z1085,Z1085⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),Z6058,(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3061 127),Z6890,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4478 u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1307,(R Z5405 u86 86),Z1307,Z1307⟩,⟨(R (R Z2268 u36 36) u48 48),Z6310,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨(R u127 Z3254 127),Z7026,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z587,(R (R Z4819 u90 90) u106 106),Z587,Z587⟩,⟨Z1505,(R Z5598 u36 36),Z1505,Z1505⟩,⟨(R u113 Z2534 113),Z6550,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,Z7151,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5005 u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R (R Z5796 u38 38) u106 106),Z1808,Z1808⟩,⟨(R u126 Z2793 126),Z6720,(R u126 Z2793 126),(R u126 Z2793 126)⟩,⟨Z3716,Z7567,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,Z7635,(R u65 Z19 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R Z5031 u76 76),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R Z1896 u38 38),Z5860,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2870,Z6768,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z200 1),Z4130,Z7754,(R u1 Z200 1)⟩,⟨Z1181,(R Z5316 u86 86),Z1181,Z1181⟩,⟨Z2143,Z6099,Z2143,Z2143⟩,⟨(R (R Z3118 u116 116) u128 128),Z6937,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4590 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R Z5510 u90 90),Z1393,Z1393⟩,⟨(R Z2344 u111 111),Z6410,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3352,Z7081,Z3352,Z3352⟩⟩,⟨⟨Z686,(R Z4871 u38 38),Z686,Z686⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5709 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z6595,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3593,Z7333,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,Z7658,(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z5086 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1958,Z5987,Z1958,Z1958⟩,⟨(R u113 Z2952 113),(R Z6826 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z259,(R (R Z4278 u38 38) u86 86),Z7790,Z259⟩,⟨Z1248,(R Z5349 u86 86),Z1248,Z1248⟩,⟨Z2162,Z6154,Z2162,Z2162⟩,⟨(R u127 Z3166 127),Z6978,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z474,(R Z4733 u76 76),Z474,Z474⟩,⟨Z1427,(R Z5537 u90 90),Z1427,Z1427⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6462,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3445,(R Z7115 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z708,(R (R Z4939 u76 76) u86 86),Z708,Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6662 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3639,Z7411,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3885,Z7683,(R Z87 u82 82)⟩,⟨Z1063,Z5127,Z1063,Z1063⟩,⟨Z2015,Z6023,Z2015,Z2015⟩,⟨(R u63 Z3019 63),Z6870,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4350,(R Z7843 u116 116),(R Z297 u86 86)⟩,⟨(R u18 Z1293 18),(R (R Z5379 u36 36) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2237 u111 111),Z6262,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3232 63),Z7000,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4786 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R Z5560 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z6522 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3496,Z7133,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4973 u76 76) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u106 106),(R (R Z5769 u36 36) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2757,Z6698,Z2757,Z2757⟩,⟨Z3691,Z7443,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z139,Z4026,Z7711,Z139⟩,⟨(R u18 Z1095 18),(R Z5157 u38 38),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2105,Z6066,Z2105,Z2105⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨Z354,(R Z4514 u36 36),Z354,Z354⟩,⟨Z1343,(R Z5419 u90 90),Z1343,Z1343⟩,⟨(R u112 Z2285 112),Z6318,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3261 127),Z7033,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4827,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,(R (R Z5608 u36 36) u38 38),Z1512,Z1512⟩,⟨Z2541,(R Z6558 u116 116),Z2541,Z2541⟩,⟨Z3542,Z7161,Z3542,Z3542⟩⟩,⟨⟨Z758,(R Z5010 u76 76),Z758,Z758⟩,⟨Z1814,(R Z5802 u38 38),Z1814,Z1814⟩,⟨(R u63 Z2814 63),(R Z6728 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3724,Z7576,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R Z7640 u116 116),(R u65 Z23 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z5054 u76 76),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1901,(R Z5943 u116 116),Z1901,Z1901⟩,⟨(R u88 Z2889 88),Z6791,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4154 u38 38),Z7758,(R u65 Z221 65)⟩,⟨(R u88 Z1218 88),(R (R Z5329 u86 86) u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2147,Z6118,Z2147,Z2147⟩,⟨(R (R Z3123 u116 116) u128 128),Z6944,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4600 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,(R Z5515 u90 90),Z1398,Z1398⟩,⟨Z2355,Z6426,Z2355,Z2355⟩,⟨Z3375,Z7098,Z3375,Z3375⟩⟩,⟨⟨Z691,(R Z4886 u106 106),Z691,Z691⟩,⟨Z1629,(R Z5717 u38 38),Z1629,Z1629⟩,⟨(R u49 Z2607 49),Z6607,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3613,Z7341,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z7665,(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),(R Z5103 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1968,Z5995,Z1968,Z1968⟩,⟨(R u113 Z2958 113),Z6830,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4294 u86 86),Z7811,(R Z270 u38 38)⟩,⟨(R Z1260 u17 17),(R (R Z5354 u38 38) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2211,Z6162,Z2211,Z2211⟩,⟨(R u126 Z3211 126),Z6982,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z483,(R Z4740 u76 76),Z483,Z483⟩,⟨Z1447,(R (R Z5543 u36 36) u90 90),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6486,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3456,Z7119,Z3456,Z3456⟩⟩,⟨⟨Z712,(R (R (R Z4945 u76 76) u86 86) u106 106),Z712,Z712⟩,⟨(R (R Z1733 u36 36) u38 38),Z5745,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z6670,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3645,Z7423,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u86 86),Z7687,(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),(R Z5138 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6031,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3035 63),Z6880,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4378 u90 90),Z7848,(R u15 Z308 15)⟩,⟨(R u18 Z1297 18),(R (R Z5384 u38 38) u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2242,(R Z6282 u116 116),Z2242,Z2242⟩,⟨(R u63 Z3237 63),Z7008,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4792 u86 86) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,(R (R Z5569 u90 90) u106 106),Z1495,Z1495⟩,⟨(R u113 Z2525 113),Z6530,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3506,Z7139,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4981 u36 36) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),(R Z5776 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2777 u38 38) u62 62),(R Z6706 u116 116),(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩,⟨Z3697,Z7460,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4058 u76 76) u86 86),Z7722,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1150 u24 24),(R Z5163 u38 38),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2121,Z6078,Z2121,Z2121⟩,⟨Z3087,Z6899,Z3087,Z3087⟩⟩,⟨⟨(R Z374 u24 24),Z4524,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1366,(R (R Z5424 u90 90) u106 106),Z1366,Z1366⟩,⟨Z2303,Z6331,Z2303,Z2303⟩,⟨(R u63 Z3273 63),Z7056,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4850 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u126 Z1530 126),(R Z5623 u38 38),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6566,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3559,Z7165,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5015 u36 36) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1848,(R Z5814 u38 38),Z1848,Z1848⟩,⟨(R u127 Z2837 127),Z6733,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3729,(R Z7594 u116 116),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7622,(R u1 Z5 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1868 u116 116),Z5830,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u127 Z2849 127),Z6740,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4078 u76 76),(R Z7730 u116 116),(R u84 Z177 84)⟩,⟨(R u88 Z1158 88),(R Z5175 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,Z6087,Z2135,Z2135⟩,⟨Z3095,Z6926,Z3095,Z3095⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4554 u36 36) u38 38),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1382,(R (R Z5466 u36 36) u106 106),Z1382,Z1382⟩,⟨Z2327,Z6342,Z2327,Z2327⟩,⟨Z3321,Z7066,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z657 79),(R Z4862 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5656 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6582,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3574,(R Z7171 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3811,Z7647,(R u65 Z28 65)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z5077 u86 86),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1919,Z5958,Z1919,Z1919⟩,⟨(R u49 Z2927 49),Z6818,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4259 u86 86) u90 90),(R Z7763 u116 116),(R u65 Z233 65)⟩,⟨Z1235,(R (R Z5337 u86 86) u90 90),Z1235,Z1235⟩,⟨Z2152,Z6134,Z2152,Z2152⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6970,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4616 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,(R (R Z5525 u90 90) u106 106),Z1407,Z1407⟩,⟨(R (R (R Z2374 u38 38) u48 48) u62 62),Z6443,(R (R (R Z2374 u38 38) u48 48) u62 62),(R (R (R Z2374 u38 38) u48 48) u62 62)⟩,⟨Z3418,Z7107,Z3418,Z3418⟩⟩,⟨⟨Z696,(R Z4910 u76 76),Z696,Z696⟩,⟨(R u88 Z1649 88),(R Z5723 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2635 113),(R Z6618 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,Z7356,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3866,Z7676,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1027,(R Z5109 u90 90),Z1027,Z1027⟩,⟨(R Z1973 u104 104),Z6010,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2989,Z6837,Z2989,Z2989⟩⟩,⟨⟨Z277,Z4318,Z7836,Z277⟩,⟨(R Z1283 u90 90),(R Z5368 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2219,Z6242,Z2219,Z2219⟩,⟨(R u126 Z3222 126),Z6990,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4754 u90 90),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1470,(R (R Z5551 u38 38) u90 90),Z1470,Z1470⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6495,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3465,(R Z7125 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z718,(R (R Z4966 u76 76) u90 90),Z718,Z718⟩,⟨Z1750,(R (R Z5758 u36 36) u38 38),Z1750,Z1750⟩,⟨(R u113 Z2738 113),(R Z6679 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3663,Z7432,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R Z7694 u116 116),(R u65 Z117 65)⟩,⟨(R u18 Z1082 18),Z5146,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),Z6050,(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3051 127),Z6886,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4426,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1304,(R Z5394 u86 86),Z1304,Z1304⟩,⟨(R (R Z2263 u36 36) u48 48),Z6298,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3244 63),Z7023,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z581,(R Z4815 u90 90),Z581,Z581⟩,⟨Z1501,(R Z5579 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2530 113),Z6539,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3528,Z7147,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4995 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1798,(R (R Z5789 u38 38) u106 106),Z1798,Z1798⟩,⟨(R u126 Z2787 126),Z6715,(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3706,(R Z7486 u116 116),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,Z7632,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5027 u38 38) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1892 u38 38),(R Z5850 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,(R Z6745 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R Z189 u76 76),(R Z4090 u76 76),Z7739,(R Z189 u76 76)⟩,⟨Z1168,(R (R Z5313 u86 86) u90 90),Z1168,Z1168⟩,⟨Z2140,Z6095,Z2140,Z2140⟩,⟨Z3101,Z6934,Z3101,Z3101⟩⟩,⟨⟨Z406,(R Z4568 u36 36),Z406,Z406⟩,⟨Z1389,(R Z5492 u106 106),Z1389,Z1389⟩,⟨Z2339,Z6402,Z2339,Z2339⟩,⟨Z3326,Z7071,Z3326,Z3326⟩⟩,⟨⟨Z669,(R Z4868 u38 38),Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5678 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6590 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3585,Z7306,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7651,(R u65 Z32 65)⟩,⟨(R u84 Z949 84),(R (R Z5081 u86 86) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1955,Z5978,Z1955,Z1955⟩,⟨(R u113 Z2943 113),Z6823,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,(R Z4267 u86 86),Z7768,Z244⟩,⟨Z1241,(R (R Z5342 u36 36) u86 86),Z1241,Z1241⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨(R u127 Z3163 127),Z6974,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨(R Z1416 u20 20),(R Z5534 u90 90),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u126 Z2382 126),Z6454,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3434,Z7112,Z3434,Z3434⟩⟩,⟨⟨Z704,(R Z4919 u76 76),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5732 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6626,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3633,Z7387,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7680,(R u65 Z66 65)⟩,⟨(R Z1046 u17 17),(R Z5118 u38 38),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u40 Z1978 40),(R Z6018 u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u126 Z3002 126),Z6855,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4336 u38 38),(R Z7840 u116 116),(R Z294 u86 86)⟩,⟨(R u18 Z1290 18),(R (R Z5374 u36 36) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2229,Z6255,Z2229,Z2229⟩,⟨(R (R u126 Z3226 126) u128 128),Z6997,(R (R u126 Z3226 126) u128 128),(R (R u126 Z3226 126) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4761 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,(R (R Z5556 u38 38) u90 90),Z1480,Z1480⟩,⟨(R u49 Z2510 49),Z6511,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3491,Z7129,Z3491,Z3491⟩⟩,⟨⟨Z722,(R (R (R Z4970 u38 38) u76 76) u90 90),Z722,Z722⟩,⟨(R Z1759 u106 106),(R Z5763 u36 36),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2745 113),(R Z6690 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3686,Z7440,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4016 u38 38),Z7703,(R u65 Z128 65)⟩,⟨Z1086,(R Z5152 u36 36),Z1086,Z1086⟩,⟨Z2083,Z6059,Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6891,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4480 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1308 18),(R Z5409 u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u112 Z2273 112),Z6311,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3256 127),(R Z7028 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z588,(R Z4820 u90 90),Z588,Z588⟩,⟨Z1506,(R Z5599 u38 38),Z1506,Z1506⟩,⟨(R u113 Z2536 113),Z6551,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3538,Z7158,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z752 79),(R Z5006 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,(R (R Z5797 u38 38) u106 106),Z1809,Z1809⟩,⟨(R u126 Z2796 126),Z6721,(R u126 Z2796 126),(R u126 Z2796 126)⟩,⟨Z3718,Z7568,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,Z7637,(R u65 Z20 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z5039 u76 76) u106 106),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z1897,Z5866,Z1897,Z1897⟩,⟨(R u40 Z2871 40),Z6781,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4134 u90 90),Z7755,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5317 u36 36) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2144,Z6106,Z2144,Z2144⟩,⟨(R (R Z3119 u116 116) u128 128),Z6941,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4592 u38 38),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1394,(R (R Z5511 u36 36) u90 90),Z1394,Z1394⟩,⟨(R Z2345 u111 111),Z6411,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3357,Z7095,Z3357,Z3357⟩⟩,⟨⟨Z688,(R Z4874 u38 38),Z688,Z688⟩,⟨Z1606,(R (R Z5710 u36 36) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2596 49),Z6598,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3594,Z7334,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,Z7659,(R u1 Z37 1)⟩,⟨Z969,(R Z5092 u36 36),Z969,Z969⟩,⟨Z1959,Z5990,Z1959,Z1959⟩,⟨(R u113 Z2953 113),Z6827,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,(R (R Z4280 u38 38) u86 86),(R Z7795 u116 116),Z261⟩,⟨(R Z1256 u17 17),(R Z5350 u86 86),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2189,Z6155,Z2189,Z2189⟩,⟨(R u126 Z3208 126),(R Z6979 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z475,(R (R Z4735 u76 76) u86 86),Z475,Z475⟩,⟨(R u84 Z1429 84),(R Z5539 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2389 112),Z6474,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,Z7116,Z3451,Z3451⟩⟩,⟨⟨Z709,(R (R Z4941 u76 76) u86 86),Z709,Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5740,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6663 u116 116),Z2700,Z2700⟩,⟨Z3641,Z7412,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z7684,Z88⟩,⟨Z1064,(R Z5128 u36 36),Z1064,Z1064⟩,⟨Z2016,Z6026,Z2016,Z2016⟩,⟨(R u63 Z3023 63),(R Z6871 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z298 u86 86),Z4362,Z7845,(R Z298 u86 86)⟩,⟨Z1294,(R (R Z5380 u36 36) u86 86),Z1294,Z1294⟩,⟨(R Z2238 u111 111),Z6270,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3233 63),Z7005,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4788 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R Z5564 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z6523 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,(R Z7134 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4976 u76 76) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u106 106),(R (R Z5771 u36 36) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2774 u38 38) u62 62),Z6699,(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩,⟨Z3692,Z7451,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z141,Z4030,Z7719,Z141⟩,⟨Z1096,(R (R Z5158 u38 38) u106 106),Z1096,Z1096⟩,⟨Z2107,Z6067,Z2107,Z2107⟩,⟨Z3082,Z6896,Z3082,Z3082⟩⟩,⟨⟨(R u40 Z360 40),(R Z4518 u38 38),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1344,(R Z5420 u90 90),Z1344,Z1344⟩,⟨(R (R Z2292 u76 76) u106 106),Z6326,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7034 u116 116),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4831 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1514,(R Z5611 u36 36),Z1514,Z1514⟩,⟨(R u49 Z2542 49),(R Z6559 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3543,Z7162,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1815,(R Z5805 u38 38),Z1815,Z1815⟩,⟨(R u63 Z2815 63),Z6729,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3725,Z7577,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,Z7641,(R u65 Z24 65)⟩,⟨Z917,(R Z5073 u86 86),Z917,Z917⟩,⟨Z1905,Z5947,Z1905,Z1905⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z6792,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4155 u38 38),Z7759,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5330 u36 36) u86 86) u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2148,Z6122,Z2148,Z2148⟩,⟨Z3124,Z6945,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R Z4604 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z5519 u90 90),Z1400,Z1400⟩,⟨(R (R (R Z2369 u38 38) u48 48) u62 62),Z6434,(R (R (R Z2369 u38 38) u48 48) u62 62),(R (R (R Z2369 u38 38) u48 48) u62 62)⟩,⟨Z3378,Z7101,Z3378,Z3378⟩⟩,⟨⟨Z692,Z4896,Z692,Z692⟩,⟨(R Z1630 u24 24),(R (R Z5718 u38 38) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z6610,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3614,Z7343,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3860,Z7666,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5104 u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1969,Z5998,Z1969,Z1969⟩,⟨Z2965,Z6831,Z2965,Z2965⟩⟩,⟨⟨(R Z271 u38 38),(R Z4306 u86 86),(R Z7816 u116 116),(R Z271 u38 38)⟩,⟨Z1273,(R (R Z5363 u36 36) u86 86),Z1273,Z1273⟩,⟨Z2212,Z6163,Z2212,Z2212⟩,⟨(R u126 Z3212 126),Z6983,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z484,(R (R Z4742 u38 38) u76 76),Z484,Z484⟩,⟨Z1452,(R (R (R Z5544 u36 36) u90 90) u106 106),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6487,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3460,Z7120,Z3460,Z3460⟩⟩,⟨⟨Z714,(R (R Z4949 u76 76) u86 86),Z714,Z714⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5753 u36 36) u38 38),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6671,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3647,Z7424,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3990,Z7688,(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),(R Z5139 u38 38),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6038,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3037 63),(R Z6881 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4386 u38 38) u90 90),(R Z7850 u116 116),(R u15 Z309 15)⟩,⟨Z1298,(R (R Z5385 u38 38) u86 86),Z1298,Z1298⟩,⟨Z2245,Z6286,Z2245,Z2245⟩,⟨(R u63 Z3238 63),Z7012,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4796 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1496,(R (R Z5570 u90 90) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6531,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,(R Z7142 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4982 u38 38) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),(R Z5777 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2778 u38 38) u62 62),(R Z6707 u116 116),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩,⟨Z3699,Z7467,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4060 u76 76) u86 86),(R Z7724 u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1151 u24 24),(R Z5165 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),Z6079,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3089,Z6900,Z3089,Z3089⟩⟩,⟨⟨Z380,(R Z4526 u106 106),Z380,Z380⟩,⟨Z1369,(R Z5429 u90 90),Z1369,Z1369⟩,⟨Z2315,Z6334,Z2315,Z2315⟩,⟨Z3317,Z7057,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z646 79),(R Z4852 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u126 Z1536 126),(R Z5635 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2546 49),Z6567,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3564,Z7166,Z3564,Z3564⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5016 u36 36) u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1853,(R Z5817 u106 106),Z1853,Z1853⟩,⟨(R u127 Z2840 127),Z6735,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3730,Z7595,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3745,Z7626,(R u1 Z7 1)⟩,⟨(R u79 Z792 79),(R (R Z5023 u38 38) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5838 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z2850 127),Z6742,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4084 u36 36) u76 76),(R Z7731 u116 116),(R u84 Z179 84)⟩,⟨(R u88 Z1159 88),(R Z5176 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2137,(R Z6090 u116 116),Z2137,Z2137⟩,⟨Z3096,Z6930,Z3096,Z3096⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4556 u36 36) u38 38),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1383,(R Z5473 u38 38),Z1383,Z1383⟩,⟨Z2329,Z6343,Z2329,Z2329⟩,⟨Z3322,Z7067,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z658 79),(R Z4863 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5663 u36 36) u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6583,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3575,Z7172,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,Z7648,(R u65 Z29 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5078 u36 36) u86 86),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1920,Z5959,Z1920,Z1920⟩,⟨(R u49 Z2930 49),Z6819,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4262 u86 86),Z7765,(R u65 Z237 65)⟩,⟨Z1236,(R (R Z5338 u86 86) u90 90),Z1236,Z1236⟩,⟨Z2153,Z6135,Z2153,Z2153⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6971,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4622 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1410,(R Z5530 u90 90),Z1410,Z1410⟩,⟨(R u112 Z2376 112),Z6446,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3420,Z7108,Z3420,Z3420⟩⟩,⟨⟨Z697,(R (R Z4911 u36 36) u76 76),Z697,Z697⟩,⟨(R Z1655 u128 128),(R Z5725 u106 106),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u113 Z2636 113),(R Z6619 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,(R Z7359 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7677,(R u65 Z62 65)⟩,⟨Z1032,(R Z5112 u90 90),Z1032,Z1032⟩,⟨(R Z1974 u104 104),Z6011,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2990 u62 62),Z6838,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z284,Z4322,(R Z7837 u116 116),Z284⟩,⟨(R Z1285 u90 90),(R Z5370 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2223,Z6246,Z2223,Z2223⟩,⟨(R u126 Z3223 126),Z6991,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4757,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1471,(R (R (R Z5552 u38 38) u90 90) u106 106),Z1471,Z1471⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z6498,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,⟨Z3467,Z7126,Z3467,Z3467⟩⟩,⟨⟨Z719,(R (R Z4967 u76 76) u90 90),Z719,Z719⟩,⟨Z1751,(R (R Z5759 u36 36) u38 38),Z1751,Z1751⟩,⟨(R u113 Z2739 113),Z6682,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,Z7433,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,Z7695,(R u65 Z118 65)⟩,⟨(R u18 Z1083 18),(R (R Z5148 u36 36) u38 38),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),Z6051,(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3056 127),Z6888,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4436 u38 38),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1305 18),(R (R Z5400 u86 86) u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R Z2264 u36 36) u48 48),Z6302,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u63 Z3247 63),(R Z7024 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z582,(R (R Z4816 u36 36) u90 90),Z582,Z582⟩,⟨Z1502,(R Z5584 u90 90),Z1502,Z1502⟩,⟨(R u113 Z2531 113),Z6546,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3531,(R Z7149 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5002 u36 36) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1799,(R Z5791 u38 38),Z1799,Z1799⟩,⟨(R u126 Z2790 126),Z6716,(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3708,(R Z7487 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7633,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5029 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1893 u38 38),Z5854,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2862 40),Z6746,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z194,(R Z4126 u86 86),(R Z7745 u116 116),Z194⟩,⟨Z1171,(R Z5314 u86 86),Z1171,Z1171⟩,⟨Z2141,Z6097,Z2141,Z2141⟩,⟨Z3107,Z6935,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z411 1),(R Z4570 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R Z2342 u111 111),Z6406,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3328,(R Z7079 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z671,(R (R Z4869 u38 38) u106 106),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5700,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6591 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3589,Z7331,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,Z7655,(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R Z5082 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1956,Z5982,Z1956,Z1956⟩,⟨(R u113 Z2946 113),Z6824,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,(R Z4270 u86 86),Z7775,Z247⟩,⟨Z1242,(R (R Z5343 u38 38) u86 86),Z1242,Z1242⟩,⟨Z2158,Z6150,Z2158,Z2158⟩,⟨(R u127 Z3164 127),Z6976,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,Z4702,Z471,Z471⟩,⟨(R Z1418 u20 20),(R (R Z5535 u90 90) u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2383,Z6455,Z2383,Z2383⟩,⟨Z3437,Z7113,Z3437,Z3437⟩⟩,⟨⟨Z705,(R (R Z4937 u76 76) u86 86),Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6627,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3635,(R Z7396 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,Z7681,(R u65 Z68 65)⟩,⟨(R Z1048 u17 17),(R Z5120 u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u40 Z1980 40),(R Z6019 u116 116),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6860 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z295,(R Z4342 u106 106),(R Z7841 u116 116),Z295⟩,⟨Z1291,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1291,Z1291⟩,⟨Z2230,Z6258,Z2230,Z2230⟩,⟨(R (R u126 Z3227 126) u128 128),(R Z6998 u116 116),(R (R u126 Z3227 126) u128 128),(R (R u126 Z3227 126) u128 128)⟩⟩,⟨⟨(R u15 Z519 15),Z4766,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1481,(R (R Z5557 u38 38) u90 90),Z1481,Z1481⟩,⟨(R u49 Z2511 49),Z6514,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3493,Z7131,Z3493,Z3493⟩⟩,⟨⟨Z723,(R (R Z4971 u76 76) u90 90),Z723,Z723⟩,⟨(R Z1760 u106 106),(R Z5766 u36 36),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2750,(R Z6691 u116 116),Z2750,Z2750⟩,⟨Z3689,(R Z7441 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,Z7704,(R u65 Z129 65)⟩,⟨(R u18 Z1093 18),(R Z5154 u36 36),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2084,Z6062,Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z6892,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,Z4494,Z349,Z349⟩,⟨Z1311,(R Z5410 u86 86),Z1311,Z1311⟩,⟨(R u112 Z2274 112),Z6314,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3257 127),Z7029,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z590,(R Z4821 u90 90),Z590,Z590⟩,⟨Z1508,(R Z5601 u106 106),Z1508,Z1508⟩,⟨(R u113 Z2538 113),Z6554,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3539,Z7159,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z754 79),(R Z5007 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1812,(R (R Z5799 u38 38) u106 106),Z1812,Z1812⟩,⟨(R Z2802 u86 86),Z6725,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3719,Z7573,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,Z7638,(R u65 Z21 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R Z5040 u76 76) u106 106),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z1899,Z5883,Z1899,Z1899⟩,⟨(R u40 Z2876 40),Z6782,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u1 Z211 1),Z4142,(R Z7756 u116 116),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5327 u86 86) u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2145,Z6110,Z2145,Z2145⟩,⟨(R Z3120 u128 128),Z6942,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4594 u38 38) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,(R (R Z5512 u38 38) u90 90),Z1395,Z1395⟩,⟨(R Z2347 u111 111),Z6414,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3359,Z7096,Z3359,Z3359⟩⟩,⟨⟨Z689,(R Z4876 u106 106),Z689,Z689⟩,⟨(R Z1627 u24 24),(R Z5714 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),Z6599,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,Z7338,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3849,Z7662,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5093 u38 38),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1960,Z5991,Z1960,Z1960⟩,⟨(R u113 Z2955 113),Z6828,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z268,(R (R Z4286 u86 86) u106 106),Z7796,Z268⟩,⟨(R Z1257 u17 17),(R Z5352 u86 86),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2191,(R Z6158 u116 116),Z2191,Z2191⟩,⟨(R u126 Z3209 126),Z6980,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z478,(R (R Z4737 u76 76) u90 90),Z478,Z478⟩,⟨(R u84 Z1438 84),(R Z5540 u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6478,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3452,Z7117,Z3452,Z3452⟩⟩,⟨⟨Z710,(R (R (R Z4942 u36 36) u76 76) u86 86),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5741,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6666,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,Z7421,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3974 u76 76),(R Z7685 u116 116),(R u1 Z89 1)⟩,⟨Z1065,(R Z5129 u38 38),Z1065,Z1065⟩,⟨Z2019,Z6027,Z2019,Z2019⟩,⟨(R u63 Z3024 63),Z6872,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4370 u90 90),(R Z7846 u116 116),(R Z299 u86 86)⟩,⟨Z1295,(R (R Z5382 u38 38) u86 86),Z1295,Z1295⟩,⟨(R Z2240 u111 111),Z6271,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3234 63),(R Z7006 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4789 u36 36) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R (R Z5566 u90 90) u106 106),Z1492,Z1492⟩,⟨(R u49 Z2521 49),Z6526,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3500,Z7135,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4977 u76 76) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,(R (R Z5772 u36 36) u106 106),Z1765,Z1765⟩,⟨(R Z2775 u62 62),(R Z6702 u116 116),(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3694,Z7452,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z146,Z4038,(R Z7720 u116 116),Z146⟩,⟨(R Z1100 u24 24),(R Z5159 u38 38),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2108,Z6070,Z2108,Z2108⟩,⟨Z3085,Z6897,Z3085,Z3085⟩⟩,⟨⟨(R u40 Z366 40),(R Z4520 u38 38),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1356,(R (R Z5421 u36 36) u90 90),Z1356,Z1356⟩,⟨Z2295,Z6327,Z2295,Z2295⟩,⟨(R u63 Z3269 63),(R Z7035 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4836,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1517,(R Z5615 u36 36),Z1517,Z1517⟩,⟨(R u49 Z2543 49),Z6562,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3553,Z7163,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5013 u36 36) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R Z5808 u38 38),Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z6730,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3726,(R Z7585 u116 116),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,Z7642,(R u65 Z25 65)⟩,⟨Z934,(R (R Z5074 u86 86) u90 90),Z934,Z934⟩,⟨Z1906,Z5951,Z1906,Z1906⟩,⟨Z2912,Z6806,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),(R Z4156 u38 38),(R Z7760 u116 116),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5331 u38 38) u86 86) u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2149,Z6126,Z2149,Z2149⟩,⟨(R u63 Z3139 63),Z6959,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4610 u38 38),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R Z5521 u90 90),Z1401,Z1401⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6438 u116 116),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3380,(R Z7104 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z693,(R (R Z4905 u76 76) u86 86),Z693,Z693⟩,⟨(R Z1631 u24 24),(R Z5719 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6611,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,(R Z7350 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z7673,(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z5105 u36 36) u90 90),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1970,Z5999,Z1970,Z1970⟩,⟨Z2969,Z6834,Z2969,Z2969⟩⟩,⟨⟨(R Z272 u38 38),(R Z4308 u86 86),Z7817,(R Z272 u38 38)⟩,⟨Z1274,(R (R Z5364 u38 38) u86 86),Z1274,Z1274⟩,⟨Z2214,Z6166,Z2214,Z2214⟩,⟨(R u126 Z3213 126),Z6987,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4744 u76 76) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1464,(R (R Z5546 u36 36) u90 90),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6490,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3462,Z7122,Z3462,Z3462⟩⟩,⟨⟨Z715,(R (R Z4950 u76 76) u86 86),Z715,Z715⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5754 u36 36) u38 38) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),Z6674,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,Z7426,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3994 u90 90),Z7691,(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),(R Z5141 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6039,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3045 127),(R Z6882 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4410 u90 90),Z7851,(R u15 Z320 15)⟩,⟨(R u18 Z1299 18),(R (R Z5387 u38 38) u86 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2246,Z6287,Z2246,Z2246⟩,⟨(R u63 Z3240 63),(R Z7013 u116 116),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z573,(R Z4797 u86 86),Z573,Z573⟩,⟨Z1497,(R Z5572 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z6534,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,Z7143,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4984 u76 76) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),(R Z5780 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2779 u38 38) u62 62),Z6710,(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩,⟨Z3701,Z7477,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4062 u76 76),Z7725,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),Z5166,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),Z6082,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3091,Z6917,Z3091,Z3091⟩⟩,⟨⟨(R u88 Z382 88),Z4530,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1370,(R Z5447 u106 106),Z1370,Z1370⟩,⟨Z2318,Z6335,Z2318,Z2318⟩,⟨Z3318,Z7058,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z647 79),Z4857,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u126 Z1542 126),(R Z5636 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u49 Z2547 49),Z6570,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3566,(R Z7167 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5018 u36 36) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1859,(R Z5818 u106 106),Z1859,Z1859⟩,⟨(R u127 Z2841 127),Z6736,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3732,Z7596,Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36152 ok36152)
