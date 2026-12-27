import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s31301 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 891794094777925652) (lf 90117)) (node (lf 12953329821) (lf 981902379597906006) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 9298276005921082507318) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 120959097602108) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3260771) (lf 990902974870536228) (lf 5033517067)) (node (lf 12349415590) (lf 113259361976336) (lf 12349415590) (lf 12349415590)) (node (lf 8929206034056162730178) (lf 8043744303011894837332) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114405) (lf 747674506507681800) (lf 16712114405) (lf 16712114405))) (node (node (lf 114359947894926) (lf 89620666875928) (lf 1062957271447273520) (lf 114359947894926)) (node (lf 16308986035) (lf 1117009263874179096) (lf 16308986035) (lf 16308986035)) (node (lf 1126020867820175514) (lf 945832893937762316) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727329366077) (lf 990889780730806280) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 1116999921246863400) (lf 7748542345840383574084) (lf 12550643867)) (node (lf 102816351084699) (lf 113260972589096) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 909832139229970470) (lf 6778560549) (lf 6778560549)) (node (lf 3408135) (lf 1062926485121433612) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1597575) (lf 3547567) (lf 7748542319452104507412) (lf 1597575)) (node (lf 1315106069256880132) (lf 9663873040) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 113262583201856) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991999184976) (lf 1062957277017636932) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86321394720907) (lf 3228021) (lf 765703200144965670) (lf 86321394720907)) (node (lf 15906201741) (lf 9150666003643397701648) (lf 15906201741) (lf 15906201741)) (node (lf 12544308438262509879316) (lf 105013292728328) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130743) (lf 81367887151112) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 119859854393368) (lf 1098999263142838320) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 8855220867485170778140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766813) (lf 882810540257738772) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606910172) (lf 945863679390810120) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51129237020685) (lf 981891933365026870) (lf 909835983359918150) (lf 51129237020685)) (node (lf 1423205656265465884) (lf 100067235512366) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1108016365720617126) (lf 105015306240048) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277077) (lf 1098955282677465100) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 91262686642212) (lf 4630683653)) (node (lf 100617059360903) (lf 6862945479326081286160) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967755) (lf 8855401031261475225664) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679251) (lf 945866978798223434) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 3416479) (lf 7748542329347709157414) (lf 5301723143)) (node (lf 96218744414351) (lf 1134999473395925016) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 108858027065352) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130805) (lf 107756703219720) (lf 16712130805) (lf 16712130805))) (node (node (lf 14295408787) (lf 927831143905607708) (lf 936849884542795832) (lf 14295408787)) (node (lf 35737953558569) (lf 113260167282716) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 93464864047140) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 945870276460675080) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489084564) (lf 12885450816) (lf 9003002010946742485066) (lf 990879889489084564)) (node (lf 96718788228421268019740704) (lf 116559910174766) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040960235) (lf 129755190755376) (lf 16040960235) (lf 16040960235)) (node (lf 3408159) (lf 990868890815528972) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 129749620228132) (lf 11208417415)) (node (lf 31338833174537) (lf 100065222246416) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448465) (lf 119861129461846) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 115455701016658) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 878294295977984016) (lf 882803388063301680) (lf 26939175854089)) (node (lf 62125695639569) (lf 954868679756480536) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711868629) (lf 666609717040283660) (lf 16711868629) (lf 16711868629)) (node (lf 16980599019) (lf 990885382684229640) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 837761900606865448) (lf 990906273405468732) (lf 13745439023113)) (node (lf 106115288719529) (lf 8855220874082240544808) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925315) (lf 115455096930340) (lf 1925315) (lf 1925315)) (node (lf 2105597) (lf 666609714691473420) (lf 2105597) (lf 2105597))) (node (node (lf 1319055) (lf 14631067738) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 9150422830154240180278) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 101161445589048) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260715) (lf 9002758786880050085908) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 90119) (lf 3391803) (lf 81370840268820) (lf 90119)) (node (lf 1581217) (lf 1080983770423492698) (lf 1581217) (lf 1581217)) (node (lf 7047012421) (lf 8855301948771138011194) (lf 7047012421) (lf 7047012421)) (node (lf 16175194287) (lf 134153237332028) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3178861) (lf 114356189265956) (lf 13624254603)) (node (lf 1507497) (lf 131951059927056) (lf 1507497) (lf 1507497)) (node (lf 8929206034056095482002) (lf 9298276023513268551766) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443547861) (lf 882782497342062600) (lf 16443547861) (lf 16443547861))) (node (node (lf 3422724115) (lf 107214597963800) (lf 108858631045168) (lf 3422724115)) (node (lf 16443187379) (lf 6420223628153316507676) (lf 16443187379) (lf 16443187379)) (node (lf 51133398294557) (lf 105012756545548) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 936849882931986440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 13087653934) (lf 9002947964452679057476) (lf 12550627467)) (node (lf 855786745484361882) (lf 131952670539816) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 134156258156740) (lf 105014501376038) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244301) (lf 76969840869388) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3260741) (lf 8117504222524730900500) (lf 1335443)) (node (lf 56628540203047) (lf 1080943082922508304) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 131954281152576) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111225898279995991730552880) (lf 909835982755938374) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731940485) (lf 3252619) (lf 91263492030502) (lf 9731940485)) (node (lf 15839084684) (lf 837755296490422296) (lf 15839084684) (lf 15839084684)) (node (lf 14295916693) (lf 6375637000) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 936830091722391560) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 138549404860440) (lf 882803388063383602) (lf 1220629)) (node (lf 101717107957911) (lf 100066027552796) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053717661) (lf 909832138022010900) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056879) (lf 1098986069003108360) (lf 1056879) (lf 1056879))) (node (node (lf 85837127537679366701088780) (lf 1135014320695902262) (lf 945864780378947654) (lf 85837127537679366701088780)) (node (lf 516151) (lf 7822257252446690033710) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 107764957872176) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408153) (lf 9002893890470824935436) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 990883183660941348) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 8855193839290336739344) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532684431) (lf 9298276011418640646208) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332403) (lf 1062960575552520266) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 3359103) (lf 8117504232420335550502) (lf 9731956871)) (node (lf 1071961176664260774) (lf 1135002771930857496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 115461539381256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956283577) (lf 120952453365768) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 954848892909928580) (lf 963859940924637212) (lf 945863679390810172) (lf 954848892909928580)) (node (lf 66524279136297) (lf 131951865233436) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 105015708942372) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 990907372917112840) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 1080969474624847936) (lf 9002956978249003581520) (lf 270359)) (node (lf 140750441922720) (lf 136351119769646) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040943819) (lf 860288695843356722) (lf 16040943819) (lf 16040943819)) (node (lf 3522847) (lf 1098955282677825548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1677795335) (lf 3440987) (lf 111055640952868) (lf 1677795335)) (node (lf 26940786647049) (lf 102264245534736) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 131956025983066) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 120959097700444) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44533509398537) (lf 864780748316999696) (lf 1062950674377408560) (lf 44533509398537)) (node (lf 11216124835161333678096) (lf 13825064984) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794139) (lf 860280996711710732) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 101158828245000) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330320810210796666888) (lf 11275624488) (lf 115455700910140) (lf 10330320810210796666888)) (node (lf 16711622825) (lf 7896026211044618059816) (lf 16711622825) (lf 16711622825)) (node (lf 1597603) (lf 6980100132) (lf 1597603) (lf 1597603)) (node (lf 17249018049) (lf 7748299120674179547148) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564827) (lf 16644333688) (lf 1564827) (lf 1564827)) (node (lf 1026937276495052932) (lf 8855301946572114755638) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177957) (lf 945860937456959544) (lf 16175177957) (lf 16175177957)) (node (lf 3506479) (lf 882786895388868628) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 7674728321559367811092) (lf 1106053)) (node (lf 417827) (lf 1117024662070427760) (lf 417827) (lf 417827)) (node (lf 7047012361) (lf 117660227125306) (lf 7047012361) (lf 7047012361)) (node (lf 16040911023) (lf 909834883244310596) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3285391) (lf 1098993765584617508) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 7896161305839299887120) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995624981) (lf 12818571312) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 945832893064773640) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 107215269134360) (lf 114356189265968) (lf 5570256915)) (node (lf 16376070322) (lf 7822176177757792567324) (lf 16376070322) (lf 16376070322)) (node (lf 1567303803656110108) (lf 105013292859412) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 139105067245789) (lf 114354578489352) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 990899677141106756) (lf 1286173)) (node (lf 9224227823600260169882) (lf 8043708250025619996712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 105014769352746) (lf 7047274567) (lf 7047274567)) (node (lf 3162383) (lf 76972793659404) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3293511) (lf 945837292588253204) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 6715317483540607893520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 7896134310629814681664) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731837136) (lf 990900782491205702) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1171471) (lf 3449251) (lf 1098969576328527910) (lf 1171471)) (node (lf 26941189349415) (lf 1134992876326060056) (lf 26941189349415) (lf 26941189349415)) (node (lf 117112149942421) (lf 6375735304) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393833) (lf 1062930883167813640) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46730922074117) (lf 878301993364799516) (lf 7305793459875714990136) (lf 46730922074117)) (node (lf 100617327796375) (lf 7822257242551085383708) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 990873288056496148) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 990900775847247880) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230805) (lf 927848738104918074) (lf 9003002008747719229510) (lf 121506572230805)) (node (lf 1564855) (lf 105564793733166) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 111057050353712) (lf 1925227) (lf 1925227)) (node (lf 3522841) (lf 909804097522712588) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 101158828245028) (lf 2617319431)) (node (lf 1384489) (lf 7084333429808762830864) (lf 1384489) (lf 1384489)) (node (lf 1071971074416623758) (lf 131955220676686) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443662547) (lf 990906273405468735) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 3473791) (lf 1062940778773151782) (lf 13892706443)) (node (lf 35737416622121) (lf 954863182198259736) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248573974) (lf 120952655151112) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 91262686642184) (lf 2056315) (lf 2056315))) (node (node (lf 5838659591) (lf 1080953531236483100) (lf 945864778902454332) (lf 5838659591)) (node (lf 66524816023577) (lf 8043708243428550230044) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 107758515421220) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 120953259130888) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 1135012670153392192) (lf 990907373722501202) (lf 221199)) (node (lf 581699) (lf 9298113871936450363438) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 909832140035276850) (lf 15772246187) (lf 15772246187)) (node (lf 3260709) (lf 909808493555646484) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2751668233) (lf 3244381) (lf 891820483057057828) (lf 2751668233)) (node (lf 57727112224777) (lf 105562780467216) (lf 57727112224777) (lf 57727112224777)) (node (lf 102157552558725185994768402) (lf 138554572243056) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250566740) (lf 1098999263142838335) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 82209907429036952849072136) (lf 927848735286345744) (lf 129749620326448) (lf 82209907429036952849072136)) (node (lf 63225878470707) (lf 16107044888) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 105012756185100) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 111055640854536) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345582600) (lf 927848736896958504) (lf 134148204068924) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 7822257249148155150376) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 860280998456541222) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 9002677717688710758412) (lf 3162371) (lf 3162371))) (node (node (lf 855771900466610318) (lf 963883583041880142) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 6912925767) (lf 116560447045686) (lf 6912925767) (lf 6912925767)) (node (lf 1957999) (lf 107764957872188) (lf 1957999) (lf 1957999)) (node (lf 3195187) (lf 990873288056373268) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 9002893894868871446548) (lf 1597573)) (node (lf 1315073083908046852) (lf 783705503086870544) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7047094281) (lf 138550948364346) (lf 7047094281) (lf 7047094281)) (node (lf 62129856946281) (lf 990899682979577924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 3482023) (lf 129749620686884) (lf 15944059559947)) (node (lf 15772016811) (lf 8043744265628499492880) (lf 15772016811) (lf 15772016811)) (node (lf 64327672045637) (lf 129755190755423) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 81366276538376) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1597464) (lf 1062964968028782640) (lf 12013707411)) (node (lf 1499191) (lf 7084333436405832597532) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 105013292957716) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 134148203708424) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143888187405) (lf 878307492667850806) (lf 1098986069003403332) (lf 18143888187405)) (node (lf 68723839311901) (lf 8855401018067335692328) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 909832139498405930) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 882782497342455820) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3539273) (lf 8707854076080038838292) (lf 1409392645)) (node (lf 127005338443943) (lf 7822122127965194256400) (lf 127005338443943) (lf 127005338443943)) (node (lf 43435743043599) (lf 8855392024062220468288) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663541456) (lf 1062958376529264710) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5301739535) (lf 3187075) (lf 91266444918822) (lf 5301739535)) (node (lf 61026049810471) (lf 864783491727163416) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832803989) (lf 6375833608) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259515448) (lf 3221520392) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981046450943836164) (lf 10469269532) (lf 7674737348549831868472) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 7600923335263932383260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1712289) (lf 1062954525352886292) (lf 1712289) (lf 1712289)) (node (lf 115457138689183988937637950) (lf 945866977925742600) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682637) (lf 1116999922454822970) (lf 945866979402203210) (lf 121506840682637)) (node (lf 35738221944865) (lf 8855301942174068244526) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315742763) (lf 120959097602096) (lf 7315742763) (lf 7315742763)) (node (lf 3440925) (lf 8117513225325939146764) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 114354578391076) (lf 4765048839)) (node (lf 57727112241189) (lf 8855220860888101011472) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 119860995244116) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 1062963868517261392) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 89619861536784) (lf 7305793452179133595690) (lf 7600842263877932630150)) (node (lf 62126769446959) (lf 12482723864) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577650887) (lf 129749620613128) (lf 16577650887) (lf 16577650887)) (node (lf 8389615675) (lf 91266444738568) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 783718705078321192) (lf 990902974870536252) (lf 12282159239)) (node (lf 11511308765289750265880) (lf 6862972514117985091624) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990887) (lf 111057050353700) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 134148204068872) (lf 8658034753) (lf 8658034753))) (node (node (lf 778255) (lf 14228414548) (lf 1062970465587101788) (lf 778255)) (node (lf 1630403) (lf 9298276001523035996206) (lf 1630403) (lf 1630403)) (node (lf 1639371844329750628) (lf 990896933328093234) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211559) (lf 1062930883167944724) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885787659) (lf 3318163) (lf 1062957271447273508) (lf 2885787659)) (node (lf 57728185999369) (lf 8043645186436697161744) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 8043744299713359953998) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549875) (lf 134153237332072) (lf 16980549875) (lf 16980549875))) (node (node (lf 87970662170764) (lf 1080971122617221136) (lf 936856480001851440) (lf 87970662170764)) (node (lf 12550856883) (lf 963883575726948376) (lf 12550856883) (lf 12550856883)) (node (lf 138003407790235) (lf 891789698409218060) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019261) (lf 6979715080) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107389979) (lf 981891932425502760) (lf 8117459212916736180292) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 7822284270745919422504) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693637) (lf 105014501015590) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 936825693676011532) (lf 3260675) (lf 3260675))) (node (node (lf 2214797329) (lf 1117005970372755534) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 138550679928886) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 111057050353724) (lf 7584210991) (lf 7584210991)) (node (lf 3326259) (lf 8117369114535909539860) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 909808493555843092) (lf 155653)) (node (lf 1319069) (lf 1080981571400237142) (lf 1319069) (lf 1319069)) (node (lf 1035941177349128326) (lf 105565599039546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 12818645052) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3309923) (lf 1062960569982205988) (lf 9597722763)) (node (lf 1384614) (lf 116557896908816) (lf 1384614) (lf 1384614)) (node (lf 8043744303020015894674) (lf 9150566961834990714964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 76969035268104) (lf 16712114389) (lf 16712114389))) (node (node (lf 114359947894924) (lf 107212852920344) (lf 1098986069003108400) (lf 114359947894924)) (node (lf 16308920467) (lf 981902372551442456) (lf 16308920467) (lf 16308920467)) (node (lf 1126020317460381850) (lf 990868890009985036) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68727329235005) (lf 97863514603528) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 1135014319756378152) (lf 8117477227315245695044) (lf 14698127515)) (node (lf 138001260109995) (lf 116559507521576) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 936853736994242598) (lf 16443613413) (lf 16443613413)) (node (lf 3457287) (lf 1098955282677268492) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1204363) (lf 3178821) (lf 8117477200926966628372) (lf 1204363)) (node (lf 1368103) (lf 927820693310210064) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 116561118134336) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 111225898279995991999184944) (lf 1062957271447494724) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9731940491) (lf 3277173) (lf 7453250308979743342630) (lf 9731940491)) (node (lf 1392780) (lf 9298239956233342550032) (lf 1392780) (lf 1392780)) (node (lf 14832804051) (lf 81370235961352) (lf 14832804051) (lf 14832804051)) (node (lf 16577880279) (lf 882786895388639240) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 131954482479128) (lf 129749620686896) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 9297942725255005323292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353237) (lf 882786897200971796) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703836) (lf 990899676335603720) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51131384569877) (lf 1116992774085738550) (lf 936857581124190278) (lf 51131384569877)) (node (lf 1564735) (lf 8855256906177794457646) (lf 1564735) (lf 1564735)) (node (lf 7584161895) (lf 105015708942384) (lf 7584161895) (lf 7584161895)) (node (lf 3293461) (lf 7305793435686459179020) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 828753594659684388) (lf 4630814725)) (node (lf 127005875364007) (lf 7084306408210998558736) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967751) (lf 9298122889031309770816) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 990902975072010314) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 3441021) (lf 8117477210822571278374) (lf 5301985295)) (node (lf 131403384971431) (lf 864786790262095896) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 111063492804616) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554745) (lf 108856349065224) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537312389) (lf 927848736091652124) (lf 891820483057057852) (lf 10537312389)) (node (lf 35737953558553) (lf 116558702215196) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 12818186276) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 990906273405468680) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084556) (lf 13087801408) (lf 1098989367538286666) (lf 990879889489084556)) (node (lf 106115624272032) (lf 117659421818926) (lf 106115624272032) (lf 106115624272032)) (node (lf 16846266603) (lf 129749620613168) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 8707854071681992327180) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3539287) (lf 134148203610148) (lf 13355901063)) (node (lf 57728185999399) (lf 8855256889685120040976) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178595473) (lf 131955757547606) (lf 132505178595473) (lf 132505178595473)) (node (lf 66528306159701) (lf 1062964973599031378) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 26939175837705) (lf 878297594512916496) (lf 97863514603568) (lf 26939175837705)) (node (lf 62126769446929) (lf 1080969471201902616) (lf 62126769446929) (lf 62126769446929)) (node (lf 2040023) (lf 105012755988492) (lf 2040023) (lf 2040023)) (node (lf 16980599003) (lf 93465468026888) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143619751945) (lf 864783498371137576) (lf 114356189265980) (lf 18143619751945)) (node (lf 136901614297257) (lf 9150368779262130241576) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925283) (lf 120959097602084) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 7231790286609372577804) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 14631329882) (lf 1564833) (lf 1564833)) (node (lf 125358554259650) (lf 9297996782744185028662) (lf 125358554259650) (lf 125358554259650)) (node (lf 16175177963) (lf 882810542673657912) (lf 16175177963) (lf 16175177963)) (node (lf 3309867) (lf 8117333085738890510356) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3506491) (lf 1062930883168141332) (lf 155655)) (node (lf 303139) (lf 1117012567442522202) (lf 303139) (lf 303139)) (node (lf 4765294601) (lf 9150449853951027707962) (lf 4765294601) (lf 4765294601)) (node (lf 16040943823) (lf 891820491177246788) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3244397) (lf 1062963868517138468) (lf 11476787339)) (node (lf 1400875) (lf 136349106503696) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 9298276037806919712880) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 891789696731021320) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570207763) (lf 102265520603160) (lf 945866977925742640) (lf 5570207763)) (node (lf 16443138197) (lf 6862945485923151052828) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605853) (lf 76972794044428) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 101162049536008) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 981891932828155950) (lf 8117513256112264724548) (lf 14698111115)) (node (lf 1126004372998078634) (lf 136350717116456) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 91266445205542) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 882782497342357516) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3293509) (lf 936830093333495828) (lf 1597587)) (node (lf 56628003266567) (lf 1116971880478343184) (lf 56628003266567) (lf 56628003266567)) (node (lf 99740291233317385788735498) (lf 136352327729216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225898279994892218925104) (lf 936857580520210502) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10537279629) (lf 3375481) (lf 882796790993518630) (lf 10537279629)) (node (lf 15839084684) (lf 864776894657298456) (lf 15839084684) (lf 15839084684)) (node (lf 121510330785989) (lf 105014500835336) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577650871) (lf 945837291111350280) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496403) (lf 756694358065217564) (lf 97863514685490) (lf 15944596496403)) (node (lf 135802102669491) (lf 9297978754052024352796) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135028616763703452) (lf 909808494965243924) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056863) (lf 909835981346619400) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 864793393975787578) (lf 8707809067571555745862) (lf 85837127663781805736280084)) (node (lf 516143) (lf 8855274920576303972398) (lf 516143) (lf 516143)) (node (lf 7584161833) (lf 107758515421232) (lf 7584161833) (lf 7584161833)) (node (lf 3424537) (lf 7748524300655548481548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 107762072780933) (lf 3490127) (lf 91266444738596) (lf 107762072780933)) (node (lf 8486285992611741450374) (lf 9150341744470226436112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071971074416656582) (lf 116562057658446) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7718199347) (lf 1062960569982378058) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 3383707) (lf 990883184466690086) (lf 11745239183)) (node (lf 1071961176664260750) (lf 837769590141796376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 115455096930312) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 6979616776) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237015) (lf 963877533110681628) (lf 990899676335603772) (lf 1237015)) (node (lf 66524279136281) (lf 136349911810076) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 12818284580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 115455700910088) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 1080971125838446656) (lf 990906274210873424) (lf 270351)) (node (lf 1153027620231119008) (lf 138550143057966) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 882810542271004722) (lf 16040943787) (lf 16040943787)) (node (lf 3178789) (lf 9003074034455920082956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 114354578489380) (lf 22541666230281)) (node (lf 57727649128485) (lf 7896044212248988041232) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033618231379) (lf 136354072559706) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 120953259155548) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 82209907356971112272592904) (lf 878307490117713936) (lf 107756703416368) (lf 82209907356971112272592904)) (node (lf 11216124835161333628944) (lf 14227767320) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 51133398278219) (lf 105012756086796) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 4026925064) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 11274838056) (lf 1098993765584617532) (lf 10330428900450345598996)) (node (lf 136902151184553) (lf 9150404808059149271080) (lf 136902151184553) (lf 136902151184553)) (node (lf 8929278100447367282850) (lf 129755190755364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105585) (lf 8117234002149041668108) (lf 2105585) (lf 2105585))) (node (node (lf 1237135) (lf 16644595832) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 9150449851752004452406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980517101) (lf 105015709335608) (lf 16980517101) (lf 16980517101)) (node (lf 3244337) (lf 909808493555744788) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7748515297854340235284) (lf 1138821)) (node (lf 1368227) (lf 1135043456478969976) (lf 1368227) (lf 1368227)) (node (lf 7047094341) (lf 119859250413626) (lf 7047094341) (lf 7047094341)) (node (lf 16040714415) (lf 936856481008582724) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3375473) (lf 120953259130916) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 8043735258429244735504) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135158341) (lf 107764958093380) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 990868890009567240) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 286744) (lf 1098992666072973360) (lf 5570453523)) (node (lf 134152768077972) (lf 8855193845887406506012) (lf 134152768077972) (lf 134152768077972)) (node (lf 12839492372788973043740) (lf 81370236092436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180253) (lf 115454224334856) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15944730714125) (lf 1135014320159031342) (lf 8707854102468317904964) (lf 15944730714125)) (node (lf 35738222026781) (lf 8043735271623384268840) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 93464864096298) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 1098955282677366796) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 8707809040083765051412) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 6862891436130552741904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 8043708263219759530048) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541484) (lf 990900776048754758) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973579) (lf 3473785) (lf 7453286337776762372134) (lf 1140973579)) (node (lf 26941189349391) (lf 783718697226534936) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470319253) (lf 105015306240008) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926621122665) (lf 1098959680723648520) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182728842672787832836) (lf 837759151358033948) (lf 7674728341350577111096) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 8855274910680699322396) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810641) (lf 990873288258060308) (lf 1810641) (lf 1810641)) (node (lf 974959) (lf 108858631045128) (lf 974959) (lf 974959))) (node (node (lf 121506572230797) (lf 981891933633462330) (lf 1062958370959196230) (lf 121506572230797)) (node (lf 1564847) (lf 7600923345159537033262) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 114355585286192) (lf 7449976939) (lf 7449976939)) (node (lf 3277083) (lf 8117504218126684389388) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 4026925092) (lf 4764803079)) (node (lf 26940786663461) (lf 95667175669776) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071970524325265550) (lf 136353267253326) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662515) (lf 990906273606893648) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 3506559) (lf 93462515286058) (lf 11745222791)) (node (lf 26941189333009) (lf 1116992771199516696) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430134471) (lf 12818645000) (lf 14430134471) (lf 14430134471)) (node (lf 8389615731) (lf 828753594659684360) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 1116982328255512604) (lf 990900775847247932) (lf 5838921751)) (node (lf 66524279021593) (lf 9298113862040845713436) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 108864469516324) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 1062970465587003400) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 1135012667535679552) (lf 8707854110164899299410) (lf 778267)) (node (lf 614467) (lf 8855401021365870575662) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 936853737799548978) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 936830091722522644) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3277149) (lf 945863679390810148) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 7600923328666862616592) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438002440724053245970) (lf 138555109113976) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 1098999268176199772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849055752) (lf 963877532305375248) (lf 134148203708464) (lf 82209907429036952849055752)) (node (lf 11289668611578869858322) (lf 16643981336) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139083) (lf 882810539720867852) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 114354578391048) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 963862690173468712) (lf 7453376426261984362564) (lf 1269787)) (node (lf 33539064487963) (lf 8855274917277769089064) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047258181) (lf 105014500917286) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 747674506507878412) (lf 3187075) (lf 3187075))) (node (node (lf 2214830105) (lf 981897979403911246) (lf 2214830105) (lf 2214830105)) (node (lf 56630687883271) (lf 117659958689846) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584211051) (lf 108864469516348) (lf 7584211051) (lf 7584211051)) (node (lf 3227955) (lf 81370840170516) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 7748524305053594992660) (lf 1138823)) (node (lf 1315106069458231330) (lf 819734300642705424) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1477224662940811272) (lf 9298113878533520130106) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 62129722695761) (lf 990899676537126980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887580933094851559428) (lf 3506545) (lf 134148204068900) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 8855401004873196158992) (lf 12550758539) (lf 12550758539)) (node (lf 51132995510293) (lf 105012755791880) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 765693303332175880) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 113262784528408) (lf 1098993765584617520) (lf 14161191059)) (node (lf 31339772796967) (lf 95667980976156) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 81370236190740) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 891820483057057800) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537319477269) (lf 12215148598) (lf 9003074065242245660740) (lf 33537319477269)) (node (lf 1423172670715281436) (lf 9150666016837537234984) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16577781959) (lf 936853737262678058) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 936825693676208140) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 9003001981259928535060) (lf 2483134469)) (node (lf 100616656707719) (lf 8855139796094808195088) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197523471) (lf 9150539929242110165056) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753663525072) (lf 1062958370959122502) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 3154239499) (lf 3219847) (lf 7305793449980110340134) (lf 3154239499)) (node (lf 61026049777679) (lf 11274616856) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443416773) (lf 107764957872136) (lf 16443416773) (lf 16443416773)) (node (lf 13872496543863466164280) (lf 97859890610184) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182981046451145187332) (lf 10940022812) (lf 7748524324844804292664) (lf 10182981046451145187332)) (node (lf 9076653869361651826838) (lf 7822284264148849655836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2105505) (lf 1062930883168428052) (lf 2105505) (lf 2105505)) (node (lf 2105595) (lf 990902974870536200) (lf 2105595) (lf 2105595))) (node (node (lf 121506572181645) (lf 1135009371618508858) (lf 9002956974950468698186) (lf 121506572181645)) (node (lf 96718788228421268288241712) (lf 9150449847353957941294) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449960523) (lf 120952655151152) (lf 7449960523) (lf 7449960523)) (node (lf 3490077) (lf 945832894541742092) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79187223900077411688054791) (lf 3408215) (lf 115454224236580) (lf 79187223900077411688054791)) (node (lf 31339370061863) (lf 9150368766067990708240) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843434513) (lf 131955623329876) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 990907379560972370) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 107212047581200) (lf 882798992432857130) (lf 1187857)) (node (lf 62125695688721) (lf 1116994970222805016) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430036119) (lf 134153237331976) (lf 14430036119) (lf 14430036119)) (node (lf 8255266907) (lf 1062940778772611080) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642887) (lf 878297596123529256) (lf 111057654333500) (lf 14429642887)) (node (lf 12953526455) (lf 7084333443002902364200) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 114362027737124) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 1099008059235991560) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 14228676692) (lf 1098999263142936668) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 7084387493895012302902) (lf 1663171) (lf 1663171)) (node (lf 1639378441600868458) (lf 105015306682418) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3424553) (lf 1098959680723779604) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5033271307) (lf 3514795) (lf 1098986069003108388) (lf 5033271307)) (node (lf 89464347826477860678582280) (lf 8855301925681393827856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410819158163) (lf 9298122896727891165262) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 134148204068959) (lf 16443662549) (lf 16443662549))) (node (node (lf 936836693155233932) (lf 1116982327450206224) (lf 945863679390810160) (lf 936836693155233932)) (node (lf 12282388627) (lf 981897974504865816) (lf 12282388627) (lf 12282388627)) (node (lf 1126020867820241098) (lf 909832137485139980) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 70926889558125) (lf 129749620228104) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85232590957988797898440714) (lf 1080956280485314600) (lf 891820485338775620) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665770) (lf 8855301938875533361192) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693605) (lf 882810541465698342) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 945832893064970252) (lf 3285391) (lf 3285391))) (node (node (lf 4362346521) (lf 1135020366734786638) (lf 4362346521) (lf 4362346521)) (node (lf 127007486173319) (lf 7822347328837284118582) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960527) (lf 114362027737148) (lf 7449960527) (lf 7449960527)) (node (lf 3359031) (lf 7305739396888977145876) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 936830091722719252) (lf 286725)) (node (lf 12953329809) (lf 1117010368419266646) (lf 12953329809) (lf 12953329809)) (node (lf 1035945575395639430) (lf 7600923351756606799930) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 129755190755388) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3342691) (lf 945870276460675108) (lf 10403029131)) (node (lf 12349415590) (lf 117657408552976) (lf 12349415590) (lf 12349415590)) (node (lf 8929188018558074372242) (lf 9150566962934502342742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549861) (lf 828739301008310280) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 107213658325016) (lf 936857579513495600) (lf 1204243)) (node (lf 8929061901273685835922) (lf 1135039055815114776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 990896930777956364) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 882806686598234120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 878307492130979886) (lf 7748569367438147846212) (lf 12550627475)) (node (lf 138001260109979) (lf 117659019165736) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676933) (lf 945860936248999974) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 8117315066942334484492) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3195205) (lf 9002920916466635718676) (lf 1335435)) (node (lf 30239724216359) (lf 963849490866044944) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 117660629778496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111225344864161882050265136) (lf 1098986074036666436) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10537246859) (lf 3309941) (lf 801731996492890150) (lf 10537246859)) (node (lf 1933482) (lf 9298275985030361579536) (lf 1933482) (lf 1933482)) (node (lf 14295916741) (lf 4228153352) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 891794094777597960) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 136350381572120) (lf 134148204068912) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 6863008536317934354460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832803997) (lf 891817739512496148) (lf 14832803997) (lf 14832803997)) (node (lf 1153060609204256988) (lf 107759119400968) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51131384569869) (lf 1116999922186387510) (lf 9002947965552190685254) (lf 51131384569869)) (node (lf 532543) (lf 7084387489496965791790) (lf 532543) (lf 532543)) (node (lf 8121032805) (lf 12818284592) (lf 8121032805) (lf 8121032805)) (node (lf 3326229) (lf 7748515293456293724172) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 91263491948580) (lf 10000375941)) (node (lf 127005875298439) (lf 92368640737296) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912858267791) (lf 9150666030031676768320) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986896979) (lf 111063493050442) (lf 7986896979) (lf 7986896979))) (node (node (lf 81605370723237347941498886) (lf 3506557) (lf 8707773021182350671910) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 11677319192) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206549) (lf 111057050353672) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130745) (lf 111055640756232) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295474325) (lf 954852741669879836) (lf 909834881834975292) (lf 14295474325)) (node (lf 66524816023607) (lf 117658213859356) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 6375735332) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 114356189265928) (lf 2056431) (lf 2056431))) (node (node (lf 990878240020267148) (lf 927848738507571264) (lf 8117513262709334491216) (lf 990878240020267148)) (node (lf 140750441922744) (lf 119858445107246) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906726091) (lf 134153237332016) (lf 15906726091) (lf 15906726091)) (node (lf 3473695) (lf 9003001976861882023948) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 101162049536036) (lf 13356032135)) (node (lf 57727112241161) (lf 9150404794865009737744) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948497) (lf 136353804124246) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 1062964968028889170) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 878301992559493136) (lf 882806686598234160) (lf 44531361882121)) (node (lf 11215908654132681310224) (lf 1116998268757737496) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 2040021) (lf 76972189581324) (lf 2040021) (lf 2040021)) (node (lf 16980598971) (lf 1062942977795899400) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759285257) (lf 878307491728326696) (lf 1098992666072973372) (lf 31337759285257)) (node (lf 12953526441) (lf 7084369471799921393704) (lf 12953526441) (lf 12953526441)) (node (lf 1990851) (lf 120952655151140) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 7453151215494289850380) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269911) (lf 16107462768) (lf 1269911) (lf 1269911)) (node (lf 116561454579844) (lf 105565330604086) (lf 116561454579844) (lf 116561454579844)) (node (lf 16980484331) (lf 882806688410271800) (lf 16980484331) (lf 16980484331)) (node (lf 3326251) (lf 828743699055116308) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 1098959680723976212) (lf 155659)) (node (lf 319523) (lf 1135026963804553306) (lf 319523) (lf 319523)) (node (lf 7047094343) (lf 9298023806540972556346) (lf 7047094343) (lf 7047094343)) (node (lf 16040943791) (lf 891820484734795844) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3260781) (lf 990907372917112868) (lf 13624270987)) (node (lf 10994520702000933650442) (lf 138548129792016) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132995625029) (lf 105012756471820) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 909804095508938760) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 107214866432024) (lf 1098989367538040880) (lf 5570224147)) (node (lf 16443187349) (lf 7084306414808068325404) (lf 16443187349) (lf 16443187349)) (node (lf 68725718556701) (lf 1062954524816015372) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 107756703416328) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 1080971124630487086) (lf 945863680867319876) (lf 14698373275)) (node (lf 1126004372998078618) (lf 138549740404776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449944167) (lf 1062954526560845862) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 945832893065068556) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 9002947938064399990804) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1134986279256260624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173398212802) (lf 138551351017536) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192107217) (lf 945864786217418822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537246853) (lf 3408249) (lf 909818389160394790) (lf 10537246853)) (node (lf 1933452) (lf 10469212184) (lf 1933452) (lf 1933452)) (node (lf 134705007206611) (lf 105014769303560) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 990873288056143880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46730922074131) (lf 878294296783290396) (lf 7453367409167124955186) (lf 46730922074131)) (node (lf 101717107859607) (lf 7084387479601361141788) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 936830092729516052) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 936857579513495560) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 12483584058) (lf 9002956972751445442630) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 9150422825756193669166) (lf 1581247) (lf 1581247)) (node (lf 8121032745) (lf 108858027065392) (lf 8121032745) (lf 8121032745)) (node (lf 3473689) (lf 891789699013197836) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1105927) (lf 3162451) (lf 1062940778772611108) (lf 1105927)) (node (lf 8486322021408760414342) (lf 9297915697060171284496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 936862535504150670) (lf 117661569302606) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577896691) (lf 945870276460675135) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 3408255) (lf 8707854085975643488294) (lf 13892722831)) (node (lf 1071961176664227982) (lf 864791188308672536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12617996332616565440534) (lf 120952453586952) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249018041) (lf 129749620129800) (lf 17249018041) (lf 17249018041))) (node (node (lf 3691192343) (lf 981874339434151964) (lf 107759119401020) (lf 3691192343)) (node (lf 35737953443865) (lf 138548935098396) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 6375833636) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 1062964968028782600) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 1116998271643877440) (lf 9003002014245277368400) (lf 778273)) (node (lf 1597507) (lf 9298086850338686091310) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 882803389875388466) (lf 16846250187) (lf 16846250187)) (node (lf 3195173) (lf 81367887282196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1677860873) (lf 3539291) (lf 120952453562404) (lf 1677860873)) (node (lf 31338833158153) (lf 8855274904083629555728) (lf 31338833158153) (lf 31338833158153)) (node (lf 63228026216531) (lf 138553095848026) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316500) (lf 1062970471157170268) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82209907429028706310520840) (lf 10939924496) (lf 120952453562416) (lf 82209907429028706310520840)) (node (lf 1466419) (lf 14362001432) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 76972189679628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 107756703318024) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428896601853558792) (lf 13087604776) (lf 120953259130940) (lf 10330428896601853558792)) (node (lf 1116998273120780456) (lf 7084387486198430908456) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876069) (lf 129749620613156) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 666609717644263436) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564823) (lf 16912769148) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 9298023804341949300790) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 101162049855544) (lf 16980484325) (lf 16980484325)) (node (lf 3326257) (lf 936830091722620948) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 8117450179329202356244) (lf 1204357)) (node (lf 1400995) (lf 702640708586242064) (lf 1400995) (lf 1400995)) (node (lf 5436383241) (lf 131953878499386) (lf 5436383241) (lf 5436383241)) (node (lf 8855513644349823500462) (lf 945863686705791044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 1062970465587003428) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 8855391997673941401616) (lf 12550791339) (lf 12550791339)) (node (lf 46734814781461) (lf 120959097626716) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 76972793364488) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1335320) (lf 990907372917112880) (lf 10134659219)) (node (lf 16376021140) (lf 9297915703657241051164) (lf 16376021140) (lf 16376021140)) (node (lf 1567320846287667228) (lf 860278798225293332) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 141304224719085) (lf 120952453562376) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537051025429) (lf 837769597188259894) (lf 9003002007648207601732) (lf 33537051025429)) (node (lf 68723839311931) (lf 8855392010868080934952) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 105014769451050) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 7231952416195958210572) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 9002956945263654748180) (lf 2483101701)) (node (lf 100617059377319) (lf 7084252365015470014480) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 9298086860234290741312) (lf 1695823) (lf 1695823)) (node (lf 132507124990160) (lf 108864469794886) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1140973575) (lf 3506553) (lf 828753597881057318) (lf 1140973575)) (node (lf 61026184060971) (lf 819747494782369816) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832804037) (lf 105015708942344) (lf 14832804037) (lf 14832804037)) (node (lf 66528306077753) (lf 91262015537160) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046451145187346) (lf 878304192388087836) (lf 882806689014251576) (lf 10182981046451145187346)) (node (lf 7010591510958326464662) (lf 9150422815860589019164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2105565) (lf 105013293416468) (lf 2105565) (lf 2105565)) (node (lf 974943) (lf 1062958370958917640) (lf 974943) (lf 974943))) (node (node (lf 88521223348365) (lf 1080971125435793466) (lf 1098987168515031110) (lf 88521223348365)) (node (lf 1581121) (lf 7822284274044454305838) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 115461539381296) (lf 8255283307) (lf 8255283307)) (node (lf 3375389) (lf 936825695286984716) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3342675) (lf 107756703318052) (lf 2617368583)) (node (lf 31338833174565) (lf 7822203192758487072784) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 138552290541646) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 114356189388880) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 3539327) (lf 882798990016774186) (lf 13892706439)) (node (lf 62125695688745) (lf 1135007169977434136) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577650899) (lf 6980100104) (lf 16577650899) (lf 16577650899)) (node (lf 8389615723) (lf 91263491948552) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 1116999920441557020) (lf 108858631045180) (lf 12282159251)) (node (lf 11511056563710617518104) (lf 9298239962830412316700) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1876131) (lf 108858027065380) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 1098999263142838280) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 13825761358) (lf 9003002015344788996178) (lf 188431)) (node (lf 680003) (lf 9150666020136072118318) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 936846585403932722) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326245) (lf 945837291111481364) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1138699) (lf 3293533) (lf 990899676335603748) (lf 1138699)) (node (lf 57728186064937) (lf 7822284257551779889168) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020455122562727954) (lf 7896161339924160348238) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114419) (lf 129755190755432) (lf 16712114419) (lf 16712114419))) (node (node (lf 114908697059469) (lf 981891930814890000) (lf 891820483057057840) (lf 114908697059469)) (node (lf 11289920813158002606098) (lf 16912449560) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407855819) (lf 882782499154460684) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 115454224236552) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 963877533915988008) (lf 7674737355146901635140) (lf 3959660571)) (node (lf 67624059232307) (lf 9297996775047603634216) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258149) (lf 860285396503117862) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 76969840771084) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 981897981551394894) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 131953610063926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 108858027065404) (lf 7584211047) (lf 7584211047)) (node (lf 3277107) (lf 1062930883168043028) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 891794097059708948) (lf 1204359)) (node (lf 10773348921001831055364) (lf 837748699420622864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477237857751449608) (lf 9298239979323086733370) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 62129722695729) (lf 107764958167108) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1206973497100812292) (lf 3539313) (lf 1099008059235991588) (lf 1206973497100812292)) (node (lf 15772115115) (lf 9150548910053085855760) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045589) (lf 76972189384712) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 81367081844744) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 117658683621400) (lf 120953259130928) (lf 12013723795)) (node (lf 30239992635415) (lf 7600842270470639566876) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766869) (lf 860285395295158292) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606975724) (lf 909834881834975240) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537319477261) (lf 13087719478) (lf 7748542346939895201862) (lf 33537319477261)) (node (lf 1423205656265465914) (lf 6863008546213539004462) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16577781927) (lf 990896932791222314) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 945832893065166860) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 1098959680724336660) (lf 4630618117)) (node (lf 127005875314855) (lf 9297861653864642740240) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929432590) (lf 9298113881832055013440) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 1098987173548294214) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 3375485) (lf 882796793409601574) (lf 5301723147)) (node (lf 91277957943850287122169870) (lf 927833887449874456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295802005) (lf 107758515421192) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259417144) (lf 101158828146696) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537312403) (lf 10469531676) (lf 8117459206319666413624) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 8855301932278463594524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752254009504) (lf 105014500835364) (lf 140752254009504) (lf 140752254009504)) (node (lf 2105591) (lf 111057654333448) (lf 2105591) (lf 2105591))) (node (node (lf 720662262378037388) (lf 12885426211) (lf 990902975675990090) (lf 720662262378037388)) (node (lf 96718788228421268288241696) (lf 9298023799943902789678) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960491) (lf 12818645040) (lf 7449960491) (lf 7449960491)) (node (lf 3522845) (lf 8707809035685718540300) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 120952453464100) (lf 11208351879)) (node (lf 26940786663433) (lf 9297942718657935556624) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965201) (lf 136353669906516) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 990907373118521426) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 878287698908119056) (lf 891806191687614506) (lf 9346855575561)) (node (lf 35737416572945) (lf 1135009369000722456) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108003719927611542) (lf 134148203995144) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255135803) (lf 882798990016725000) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 819747502097350696) (lf 1098989367538040892) (lf 14429905047)) (node (lf 12416639145) (lf 95668786282536) (lf 12416639145) (lf 12416639145)) (node (lf 1892515) (lf 114355585286180) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 666609713080860684) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 14362632278) (lf 9003074078436385194076) (lf 1319067)) (node (lf 1728707) (lf 102266795671606) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 97863514972210) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162411) (lf 747678905225494548) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5033287691) (lf 3162467) (lf 108858631045156) (lf 5033287691)) (node (lf 89464347826477860678565896) (lf 9150449830861283524624) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410953375891) (lf 9150566958536455831630) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 666609712007053320) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114358941237388) (lf 1116999919636250640) (lf 990899676335603760) (lf 114358941237388)) (node (lf 16308953267) (lf 1135020364117164056) (lf 16308953267) (lf 16308953267)) (node (lf 990912328639266970) (lf 936825694683004940) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 70926889492541) (lf 134148203610120) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537361555) (lf 1080971124227833896) (lf 8707755023276515573828) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 9150449844055423057960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 882796792805621798) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 990868890009763852) (lf 3293443) (lf 3293443))) (node (node (lf 4362346513) (lf 1135020368882270286) (lf 4362346513) (lf 4362346513)) (node (lf 127008023044231) (lf 9150539923744552026166) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927759) (lf 115461539381308) (lf 7449927759) (lf 7449927759)) (node (lf 3424567) (lf 828743702276407316) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 945837291111677972) (lf 548869)) (node (lf 1319057) (lf 1135024766928781398) (lf 1319057) (lf 1319057)) (node (lf 5436399685) (lf 7822284280641524072506) (lf 5436399685) (lf 5436399685)) (node (lf 16175194319) (lf 129749620613180) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3211625) (lf 990906273405468708) (lf 11476770955)) (node (lf 12349415590) (lf 119856431841296) (lf 12349415590) (lf 12349415590)) (node (lf 8929206032956583854226) (lf 9298239994716249522262) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980549845) (lf 76969840574472) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812111379) (lf 107214061027352) (lf 990900775847247920) (lf 1812111379)) (node (lf 12416606357) (lf 1135043453861691416) (lf 12416606357) (lf 12416606357)) (node (lf 68725718605909) (lf 990868890211549196) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 891813885987192840) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 11678277678) (lf 936856481612562500) (lf 14698111123)) (node (lf 138001260044443) (lf 119858042454056) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547845) (lf 990896932522786854) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 747674510937079820) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7748569341049868779540) (lf 1597579)) (node (lf 30239724199943) (lf 981863889643962384) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 119859653066816) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111225898279995991998988336) (lf 909835989198389318) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86321394720901) (lf 3342709) (lf 828753594659766310) (lf 86321394720901)) (node (lf 15839084684) (lf 756690501989793816) (lf 15839084684) (lf 15839084684)) (node (lf 16443416787) (lf 12818087944) (lf 16443416787) (lf 16443416787)) (node (lf 16577781975) (lf 909808493555515400) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 136352529055768) (lf 1099008059235991600) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 7084369465202851627036) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 891794096455729172) (lf 16980353181) (lf 16980353181)) (node (lf 1056887) (lf 1062957271447273480) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 1135007172595253302) (lf 8117513257211776352326) (lf 85835946946058649289785356)) (node (lf 516155) (lf 102266258800686) (lf 516155) (lf 516155)) (node (lf 8121098345) (lf 107756703440944) (lf 8121098345) (lf 8121098345)) (node (lf 3375385) (lf 882782499758440460) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3440975) (lf 909818389160312868) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 7822176171160722800656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113813078204559) (lf 9298239982621621616704) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 111057654505546) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956875) (lf 3539325) (lf 9002920926362240368678) (lf 9731956875)) (node (lf 855780147877691534) (lf 1080959575597105176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 114355585286152) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018101) (lf 114354578292744) (lf 17249018101) (lf 17249018101))) (node (node (lf 14295408773) (lf 954870333855924252) (lf 936856480001851452) (lf 14295408773)) (node (lf 31339772715033) (lf 119857237147676) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 105015306240036) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 1098992666072973320) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489035404) (lf 954868679756505152) (lf 945870277937086544) (lf 990879889489035404)) (node (lf 1153027620231119008) (lf 131953073193006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726059) (lf 134148203995184) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 1062926485121990668) (lf 3490079) (lf 3490079)))) (node (node (node (lf 891803995751956615) (lf 3391835) (lf 107756703416356) (lf 891803995751956615)) (node (lf 31339370061861) (lf 7084387473004291375120) (lf 31339370061861) (lf 31339370061861)) (node (lf 131955422773392) (lf 138552827412566) (lf 131955422773392) (lf 131955422773392)) (node (lf 66528306045013) (lf 1098993770618060882) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 44533509398541) (lf 837759150552727568) (lf 101162049536048) (lf 44533509398541)) (node (lf 11216124835161333678120) (lf 1135012667535654936) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16644751572) (lf 860278797688422412) (lf 16644751572) (lf 16644751572)) (node (lf 16846315739) (lf 97859890708488) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 11274616867) (lf 990907372917112892) (lf 84626873552489231146975240)) (node (lf 16711688377) (lf 100066832859176) (lf 16711688377) (lf 16711688377)) (node (lf 1990819) (lf 12818645028) (lf 1990819) (lf 1990819)) (node (lf 2105593) (lf 7674512144379207122956) (lf 2105593) (lf 2105593))) (node (node (lf 1269903) (lf 16107724912) (lf 1269903) (lf 1269903)) (node (lf 125357547602052) (lf 7822284278442500816950) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104396091621) (lf 891817741928415288) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 81367887380500) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178813) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1117024659922944112) (lf 352291) (lf 352291)) (node (lf 5436399625) (lf 116560715481146) (lf 5436399625) (lf 5436399625)) (node (lf 16040911055) (lf 909834889686761540) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3342701) (lf 115455700910116) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 8043708236831480463376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327672045651) (lf 105014501302310) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 936825693675814920) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422773267) (lf 105564055535640) (lf 990906273405468720) (lf 3422773267)) (node (lf 12349489300) (lf 92369446043676) (lf 12349489300) (lf 12349489300)) (node (lf 1567320846287716436) (lf 1062926485121916940) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139105067245805) (lf 108856349261832) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 1116988376039227438) (lf 9002956971651933814852) (lf 8043618171440365453450)) (node (lf 1126004372998013082) (lf 7822347321140702724136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7986815079) (lf 1098983323579875366) (lf 7986815079) (lf 7986815079)) (node (lf 3326221) (lf 990868890009862156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3162439) (lf 8117513229723985657876) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 6198808649475800924176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 981897982089117834) (lf 7822347334334842257472) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303419347153) (lf 945864779774967878) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 702640716170477700) (lf 3424633) (lf 91266444820518) (lf 702640716170477700)) (node (lf 1433647) (lf 927827290380009496) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 12818186248) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 81370839941128) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 819744752848519196) (lf 101162049568824) (lf 46731190542357)) (node (lf 135802102669479) (lf 102265050841116) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 945837291984273428) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 945864778902454280) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 13087752250) (lf 990900776652734534) (lf 86322065875085)) (node (lf 1564859) (lf 9297996778346138517550) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 111063492804656) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490073) (lf 8117477196528920117260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3227987) (lf 97859890708516) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 6715398548333900709904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071971074416656526) (lf 119860592590926) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846332147) (lf 945870277333106768) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 3441023) (lf 9003001991155533185062) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 12214255640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 120959097602056) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284664) (lf 134148203511816) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838675991) (lf 981891931620196380) (lf 1098986069003108412) (lf 5838675991)) (node (lf 66524816023593) (lf 7896134290838605381660) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 107764957872164) (lf 1925349) (lf 1925349)) (node (lf 1153058960071049406) (lf 1098993765584617480) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 221207) (lf 1116999922857476160) (lf 1098992666073170000) (lf 221207)) (node (lf 565315) (lf 8855392014166615818286) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 891817741525762098) (lf 16846250155) (lf 16846250155)) (node (lf 3227941) (lf 882786895388770324) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751602697) (lf 3178845) (lf 6979813412) (lf 2751602697)) (node (lf 57728185999397) (lf 9297996761853464100880) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222141603906) (lf 136355548954736) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798484) (lf 1062970465587028060) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907429036952849072140) (lf 13087408144) (lf 6979813424) (lf 82209907429036952849072140)) (node (lf 32439284424723) (lf 14630469656) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 860285394758287372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 108856349163528) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 927833893154439208) (lf 1098999263142838332) (lf 10330428900450345598984)) (node (lf 1531963) (lf 102265856147496) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 134153237332004) (lf 7315726437) (lf 7315726437)) (node (lf 2105537) (lf 8707529812508821061644) (lf 2105537) (lf 2105537))) (node (node (lf 1564815) (lf 16913031292) (lf 1564815) (lf 1564815)) (node (lf 5839118407) (lf 113261912113206) (lf 5839118407) (lf 5839118407)) (node (lf 1135039063399416036) (lf 1098983324787834936) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162419) (lf 945837291111579668) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 882786897804951572) (lf 1335429)) (node (lf 1466531) (lf 756683904919994384) (lf 1466531) (lf 1466531)) (node (lf 7046995977) (lf 136351925076026) (lf 7046995977) (lf 7046995977)) (node (lf 1974385) (lf 945863680263340100) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3457393) (lf 1098999263142838308) (lf 1155085)) (node (lf 11745452171) (lf 9298113855443775946768) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158293) (lf 12818645087) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798679) (lf 1098955282677071880) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 548888) (lf 115455700910128) (lf 10403094675)) (node (lf 16376070292) (lf 6862972507520915324956) (lf 16376070292) (lf 16376070292)) (node (lf 14832853205) (lf 860280997248581652) (lf 14832853205) (lf 14832853205)) (node (lf 141304224719069) (lf 6979813384) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025421) (lf 864791194952532022) (lf 1062957271447568452) (lf 33537051025421)) (node (lf 68723570860061) (lf 9298113868637915480104) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 882810541734133802) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 828739304229896204) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 990873288862040084) (lf 4630585349)) (node (lf 96218610196615) (lf 85771570872336) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 8043735284817523802176) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837136) (lf 108858631249990) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3154255887) (lf 3539321) (lf 990883183661121574) (lf 3154255887)) (node (lf 25841409253391) (lf 837761893560287256) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443482325) (lf 12818284552) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515496) (lf 93461307228168) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981044251920580612) (lf 864780749122306076) (lf 7453376419664914595896) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 105563585773596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2105553) (lf 81370840555540) (lf 2105553) (lf 2105553)) (node (lf 909407) (lf 1098987168514752520) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 1116994973108994106) (lf 8117513259410799607882) (lf 121506840682645)) (node (lf 35738222010417) (lf 7896071250339426730030) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742795) (lf 115455096930352) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 9002947933666353479692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3391829) (lf 111055640854564) (lf 4764852231)) (node (lf 22542605918217) (lf 7895990169053459496976) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965263) (lf 117661971955796) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 1062963874087403600) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 131954482479139) (lf 93465468076074) (lf 13892968591)) (node (lf 35737416622097) (lf 864793387331960856) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430134423) (lf 129755190755336) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 990883183660941320) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 936859778536783932) (lf 14429642899)) (node (lf 11511308769138242404392) (lf 9298275991627431346204) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1925351) (lf 111063492804644) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 129749620686856) (lf 8658034801) (lf 8658034801))) (node (node (lf 778263) (lf 13826023502) (lf 1098993765584797778) (lf 778263)) (node (lf 1614019) (lf 9298239972726016966702) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 945860937054306354) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162407) (lf 990873288056274964) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006739467) (lf 3342685) (lf 107759119400996) (lf 1006739467)) (node (lf 57727649128457) (lf 7896071233846752313360) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222074355730) (lf 8043735292514105196622) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664576213) (lf 129749620686943) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114909770817677) (lf 1080953530431176720) (lf 909834881834975280) (lf 114909770817677)) (node (lf 11289920815357025861650) (lf 954876376337989656) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855771) (lf 891817738975625228) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084797) (lf 120952453464072) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 981877088682983464) (lf 7748524331441874059332) (lf 6107144219)) (node (lf 32439015923739) (lf 105564391079976) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 860288695038050342) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 909804095509135372) (lf 3227907) (lf 3227907))) (node (node (lf 4362346525) (lf 1080977173353726030) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 136351656640566) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 111063492804668) (lf 7584211023) (lf 7584211023)) (node (lf 3309875) (lf 1098959680723877908) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 9002902902068126203924) (lf 1335431)) (node (lf 10773348921001831055364) (lf 864770297587499024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477237857751433224) (lf 9298276008120105762874) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 62129454063665) (lf 107759119622212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1206980094170578948) (lf 3178869) (lf 765703199339659302) (lf 1206980094170578948)) (node (lf 8633913991695749628042) (lf 9298122862643030704144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 81368088477704) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 801722100888010760) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 117660831105048) (lf 1062970465587003440) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 7822203199355556839452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733455517) (lf 105013293056020) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609606975708) (lf 936856480001851400) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537050976269) (lf 981884785264377910) (lf 8117477228414757322822) (lf 33537050976269)) (node (lf 1423205656064114716) (lf 7084369475098456277038) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15503777959) (lf 105014769811498) (lf 15503777959) (lf 15503777959)) (node (lf 3227925) (lf 76972793757708) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 9003074038853966594068) (lf 2483200005)) (node (lf 127004935774343) (lf 6420223621556246741008) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912858300615) (lf 8043744292016778559552) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255348851) (lf 936859779543466058) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154239495) (lf 3391869) (lf 891803992664358950) (lf 3154239495)) (node (lf 91277957943850287122137102) (lf 1116985074618007576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416725) (lf 108864469516296) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710125199416) (lf 4026826760) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 117108525670547) (lf 13087506460) (lf 891813888269008952) (lf 117108525670547)) (node (lf 1515577) (lf 9150449837458353291292) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 105014769303588) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 1098989367538040840) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 12886237248) (lf 8707854105766852788298) (lf 8117288054694580748428)) (node (lf 96718788228421268288176160) (lf 113261375242286) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7181262891) (lf 6980100144) (lf 7181262891) (lf 7181262891)) (node (lf 3359007) (lf 9002956940865608237068) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 6979715108) (lf 13355835527)) (node (lf 57727649128487) (lf 7084369458605781860368) (lf 57727649128487) (lf 57727649128487)) (node (lf 16174948559) (lf 138552693194836) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056519836713138) (lf 115461539561554) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854093) (lf 756694357259911184) (lf 8707854088174666743850) (lf 26939175854093)) (node (lf 62126769446953) (lf 12885426200) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761493) (lf 860268902083624972) (lf 1761493) (lf 1761493)) (node (lf 16980599027) (lf 891806189405683720) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 878301994170105896) (lf 945870276460675132) (lf 963870385950048390)) (node (lf 16711622839) (lf 7822203205952626606120) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 115461539381284) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 666609713886167052) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 14362894422) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 7822257256844736544822) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868452) (lf 1062954527366152242) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244331) (lf 8117315071340380995604) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2885902347) (lf 3228003) (lf 945866977925742628) (lf 2885902347)) (node (lf 12349415590) (lf 9298023783451228373008) (lf 12349415590) (lf 12349415590)) (node (lf 133605361344659) (lf 9298276019115222040654) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980582645) (lf 76968229961736) (lf 16980582645) (lf 16980582645))) (node (node (lf 936836693155233932) (lf 1134996725959720976) (lf 107759119401008) (lf 936836693155233932)) (node (lf 12550824083) (lf 981901273039798296) (lf 12550824083) (lf 12550824083)) (node (lf 1126020867820241050) (lf 945860934504169484) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329366109) (lf 882803388063301640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 1116985074618228776) (lf 9002902928456405270596) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 9298023796645367906344) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 891817740720455718) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 76972793561100) (lf 3318163) (lf 3318163))) (node (node (lf 10805813393) (lf 1117009268907638868) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 9298113876334496874550) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927727) (lf 120952453587004) (lf 7449927727) (lf 7449927727)) (node (lf 3506487) (lf 882786895388966932) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p31301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12490642c987660b22167c3b3059d0f961eb83e487c70f5c1f1442f87b610ba216c3db08590cde1d8833686770ec419d433d87620cf2240c3dd09010e461d7839087170ebc1c54389875e0e22126c213049909261098248849f084c127448387ba120a123c213048d10161ec8404866b0ec419a433987620ce2182c21706090a7e10a829e88070f6420143ff87b20ffa200c3d9080110c61ed843088670f6c219448787ba121a1e2c3ad07890f0e1d683c295a70f6c8f945698ad22b4a975c201250d48e61d8923887d301241f452e98c1218e2973c10125cb017412547ab91621eaa3e0c7c103b51f6e45887da90c321ec43047fd91621ff2971c05d03e14b863048632a5bf08041e452dd8f4622921f5c58507d50b163a782c503e14b6e10b86e50dbe0c1296cc0d3019e00b296bcff121da067c7c752d58dc6148438f448587ba1212969c3b301964872968c1f7072605d40d5518b892e462a967c49f092e4632966c18b018e07c23dec8210f794b2e0bc86dd08d613b2964c6e507154aee95d90731f9e124483a4b658c0a180c2b548af916222ba566cacd16ca2ae41a28ab496cb0d441a58b64959b0d4c1a4834f15994b1e05581c4a16f3c5c74a819f1d5d2afe81d9195092a4752242c65d09090d1e1a38abe9fbf05fc05281bc9f0b1d7c2f5871c97d740348b58495229d1216092848495cb3f7c7c2819f216d2b4e2ad802104990e361d7838c8fcb204c3f24347868e0d341a18b6a868f2df41a38bea957f2b4c55f834115c94b1608d8486a58716742cc874ea5830a541c542f584220bd25ddc2db17754afe1ee811b09094af6372838ca5774aec7ea848d1fad4aee24d849521194ae66158b4b0726305a92cc75f24b10f1e3b183c6a56f0f7424249c592e2246c1a689c4910f24641a689c28fcf221c3f352b5816e0afa1c7c3af071d4ace1d786e5071d4ac60c081c2a55f07fc05580fe859b0ecc16652ad841e01e414652ab85924aa6308860d0ad54a9e1078079052548261e985bf24124a8a952c03d25414a8e107808105254a862bc83e0905721e4415529f821600fc24b922f245204da3d1c8790f454a7641687a590261e9294dcf491eaa124c7915299a53212742488f4ea5333d2424b8f54a52f155c2ac86f0a3f3167c8fc52958e8e1d143a18243067a07ac167529388c24a46066844ea51f0eb43b781c6a51b1dbc10483c8a51717e41d582db016e0af2944c0cb01fd4a1e3b183c8a50b1d541de5283840a0f22392c0ab014a1c9402e802ca50315dc01a923ea4ff15dc38085dca4fb15ec2dc820f00f2490c148927b8fba1f2a93cc1030f3949de935875d0e9d49d61039268a4e7020414847ef852e0a64219410391721fba07ec10303c203f28cdc2d505be294283cd0790afe15ec8cd5079a0f215dc83d48258ad619cc2f74489824a1222191c3a906451e163c28824a4e30c9c8fc526f82ae00b40be81f0a4db232c3f347b791821eda935c6e10dbe15aa934c0cb0201092e109824aa4cf022421851f9842647e21e5c3ad079549960e880eea4c71b8c2908720a417035c9055261811210ca92fc3a9044a17e415f81d50649497636e817906f9496e1d786ed24b3180c3a743e780920f9a0e3c209079507160e281dd038d491e2a592470bb9495e1a6834717c9087e2ba821ea4ab1f343c2c8bb0f09494e3048636a4a3222c3e7524f90b2232c3d3524d8dfe1772925c26b043949262a9854d0805491e44488b910f9491637f849d0cdd490e105803b044149062db85d8a47f082c110523d904e222e454888aa4771c0433752398d56057419c483b907622e441152378c2e119a91ac83b11721f2a919c57d0082127c1f05231892e042c09c522f8afe0882916c3d50c82042c23a522b827248a63e887a191221e82913c14f0d2648960b792238d7a48863d7887b1169487e3038636a43b1824166521b8752053434a83250d7a485e3fd88cb115518ee37184fe8bbf0f6c90b45db8bbe15042ed46358c6a1cfc31d52198b6e177290bc5d1012610c290ac6ed071548462b586150c9e1d3a002c00500064842909c117022a07c2905c613089d0b2e1d982caa3c7184c2294725835e06d405281f1022a478a391c7230e761c928f1c213015e00b40d781b523c5001e00380012415484632182f4906321e4418520f8e7218a446488879196224a417c8b910751dce3b9882e90a30014001920e87d30f5c1f447dd91721f723bdc77b10a11dd63ba8886a41f0dc432182f68feb1dec3fa520d87ae12f41f2520b8b6e109a3ecc7d911761fc2904c42710831dfc3f144c78bba20ec45c888887d3161c26383e8858f0ecc163477f8efe2102903c3d707d11f5e45c87d6a40b0f5c1f352038fe61f7e45487de8f2f22643cb415782ae056c016520182b2055401643c9875a0f228ffc6e323fb060c27f51fb816e0b5c07851f980ca09328fbc807119622f21dfc3a5077d47d60ef81e5038547ce0bf8183086547c639f83d907b6114a8f7c2130042156c12751ed83c2079c0e1421d841608728f5c7410e7606041c651e9a3d2272c47582db130947a68f4898d05ae23e28f3d1e7138547a616c82e311c5479e4c482d913cd479602e91e380c207c252dc2d905c6296a8f0c04707d5477e8ef91e1006200d47ae51e1a3be3a6401d8e7ca3bf00cc01c803f1cfd) (ReplayFast.packedGroup 6 0xcf29e7c06d02dd4f36233853ca7971b5c38653c985b6189a9e3c16f278b1ebc3ff480b901606aa9e1c15506694f0696c82cca77f0f741ed84fca77b17c49ab53bb81ae0b329dcc18103814ede34c8322a6b74d6c42353b58ede14f29d9c73b0e7e14040f3844ea7631ef40d6480b8f76202a463c1750db2231c0d653af8f561e0a926c0510b2649329d6c7bd0e154eae14b82caa7530e9c403878106fa052c1768338a74b08d416482c70e924e929d3c2cd274b07ac19d53a3852a4ad606b92b4a4a70a84929536584064d929d0c04707d54e7e0f381008f531eac40c83c0835307cc09781710f5206a29cec18303e14e6e0c1851b03854e660c6838ca72f04bc0d45395877e06b49c9c7bb10394c6e3b0931aa7231d7c2f59252a71f1d14994538d8eda4a0a9c5c5330e414e262998ef6a70f04a40b5536782ea4d9a0bfc17d02fe00b29c2c223050d4d9e1cb9366a70705340b75287840a4a1a41cc79b10714e062d5806f253d4dfe0c092b2827f05f409f81c0a6fb1cf43a187208f1f1e3c447537b8ec21b9439046a38d461d3a32bc6570e9d4de610087bf8eda0f223bfc4270efe1efa9bbc5cf053d4dd637185190e414dce3b893718f9648fa9b7c2952652079c959536d82ea0e4c0d6536b87321d541df5369816e0b5c07753678db20dfa9b2c76b0a794d8e2c39206a6bf1d549af53618eda18e29afc3bf0e1a4d764488816a6b72174268535980da03c29abc0b103a218aa9aac04707c94c9e3ad9326a6a7088c14153518f561e529a7d26d0f254d3605480fca6970ef49a4d2f102dd4d1e900833aa68b030c21e53438dde140a9a0c12f02d54cfe2f4856aa67b02a4051802ca6770fbc99cc699266f054c2685335817210f42088628a6670b5c05b932ea6630114057532f877e4bf4077532d8bf20b64993532b81964ca614a82caa64f4c049798626918f1c343dec7bd118d4c9610380cd02014c8e0bc86dd06fd4c860bc84eea63f0a7c1535265a4ca06b298ec58507c54c6e10185270a794c660c18500a62f11e427d531580de03c2989c49723094c462cf8404a61f05dc285930d8dae13ba985c57b25da4c2692885dca60f06343778500a60b04bc0d5530382d21ec4436462b86fe0a2c16546258c561ca4312530183ee4bfe3ad83bea5fb1e6440e52fb81960b2a960c0cb25814be644b8628a5ef1b8c28052f58bee0fbc21e52f3903e22723d4c7b70f514bc63d7881c883b0fbc20e52ef88d613b2965d22f01e14b0630482caa56b184c16552ab8c020afa950c0970ba60a9a94fc0f1245e18a2942c77b105149ce132905ea4bf2244386525984020f2a926c00f0f7d492e0ed887ea48b03bc313922f8f36227290dc60708a1482605c80f0a3f718241644725808a1c92162c3b3058920962c18824a3370ecc95548d585aa497a469c577248923462bf923a919f15dc92648cd8696486a465c52d2595232637092589183020490448bf87564ad245dc3b325810d1e566834691730b848cd48b1874a4a12454c20b253d228e1e792a0913316fc93947ef87b61fba0e3c76b038d21ee01f922e90f315fc91f421f8416087a435c57524950bce10882f28433082c10c43c1874a0f0215ec3ab05790a3e107828e8527083c1494291841e0a42215c3d3085520860fe91fa864b0ea41924233841a08ca117c20d045d08c61068230845b083411642bf87560afa213c3d3084d0c861d48320863f0ea418f437b874e0dea10dc20b04350a36107828c85ef084417b43bd874a0ef21ddc3a507750f861e783e088e70f5423943f587a20fd2237c3d508dd11de1ea847688e30f5423844ef8a5a13ba3c8c8210f21207e410881e901b20844064801904220023d8c8210f611e6e410879a83b721ec0ed47bb90f61eea425c87b1095204e43d886a8f3321ec3cc47af90f61eba3f6c8130fd91f5640987d48f1f204c3c747f990261fe2007c879001d21d643c88748f1b21e43c6485390f2214a3bec8990ef9225e44c8896909322644244837913220da42ec8b110b920d645888349123230445f48679182219a42bc8c110ad202646088088f93232c3e4478191961e02432c8cb10c921664658858908b232c42248079196201a3fdc8cb0ff505ee448817a910b22444514873912221ca408c89110212016448880490e322a4438483d915220f23f5c8a90fd51e264548788900722ec40147c591721f12062c8b901891dc645c8770909b22e4426473991a21ce2441c8d50e712206466873890ff234c39c487d919e1ce23e4c8c90e71152e440854a8f8f21fc2a547c590fa152a3e1c8850a951efe441854a83b71f1c0ed47b38f8a076a3c8c7c903b51e0e3e181da8f031efc0ed417b8f6605ea062c7910189016e3c0805a8efb1e0c02d400f8efa003a3bcc779001d1dde3bb800e8ee31dc40074221841615dc1104379874e0de21bec3a706f90dfe1d3837e89db14b427644cf8a5e133a266c52f0999134629784d0887b14c421e442587a61092214c3d30851108e1e9842288eb0f5423a43eb87ae0faa964c3af25910f1e1d683c6a3c30f5c8f052bd875e4af2962c3dd258949c62cf9270a54716fc95144898cba1222930c3db24c148ce1e79232a5db15ec921525d874e4972933c3db24cd0f9e1eb83e6a43b0ecc90e5215808e4812906c3af242947fe29091fea3e7)) (q (ReplayFast.packedGroup 6 0x360c6c28d7b082636226c2c4c11a2a360602484c307c935fe3e587d30f9e20bc3c6888b084e027422d85d89af34e4c0d54d7789a610126b9cd8f061a515c6bb4c0d80f63032655c43f0bbd274e0dd81488983130424589d31b1e127c24b8d7b1b0a36246b9855107ca00546558d7f256d35d627892609ae713044e994491b1d35c604085bf0851339e03d809e965b161c1f149d39b1232ac4e984c10916105ca2349d38b0e362420b8d7a898351ac59687d1110a34f401f87d30f4604e42608ce71b1e274c6c68d810f9e222c05d8d7907321772673c0bb28c219bc1cc8d7893a7274c6c385830e3632ac69e803f28d6274c6c38b2d0fa61e8c09b81390f96040c05d81651aee0c2425b86cb1af235d43458393191f18f417b44c19a7a274c6c3856d0b0215fc6bd84c11b1d274ea358d3d007e2cb43e987a313a604e2596ccab1a7a50f4a16466990560f8205dcd791a7a36242ba8669007e48fc3e9878d02520ebc0f181e907660eb405d8d75191e339c0de819f165a0dc46b88d730b8e0a7c03a809e9ae70ab4647c0bb1aea34f46c485750cd200fc91f87cf11160ebc1d98c8f06e235c41508087053e36346b985b128a1323e33480bb1aea323c6c78d3d1b1215d401f923f0fa220443e5810328d60ebc1d682f70736192c0d18d851b0e12b4603812f15ad02ee6478d8f1b1234f41d783ad0612519c6bb8d8504de515405d9470a8ab34f46c48c8f1b1e0c246bb826f0cd204a40f181e9075a339c0de819f050a2c3205dcc8f1b1e34f46c485750cd200fc91f87d30f4651ac05d8139092a12446bd93d71b0d02ee6478d8f1a7a36242ba8669007e48fc3e981a3072e361c05d84951af64f5e2c3946c991f34f46c485750cd200fc91f87d1110a1f4c3d187cb109a51ac0948c8f075e0e8c1d883b3075a1984a308317062a0cfc17694671b0a48c424b8473033e06540cd866f11a2339c1cb8d8d17b62e9415093d71ae20acc6b9543f8ffe1ebc0b54669850619a2606c7d30f1a027a334cd15181a0c346c79461060e35d46bc8d3d1b1215d41d783b3075a51d4a1f821b28aa2db43e987d106e21e344428d710cd2171c1508397053e339c03a803b013d50fe6c4943f1a7951de3e888850cd151d61d883ad0d5e0db2606c3b1075a35dc60686af05020d1aa39c3b107660eb45cf834b158530366068d3d1b1235dc13783af075a51c61408b6c981b51c41858d751aee34f46c4826f0aea086c6bc87cd0eea1d343a083ad06e235c410a8c0d0cfe19d4340828112ca35cca398b7b0b5e18cc2f1858b0ad551ce30b861d28463632606cd3d1b1235dc13783ad181951c669e8d891aee09bc3a0874b075a363c36786b5181b0a045be44c189820f8a4e9c1a31af1271e2868c2c81771e8ca358d3d007e082c64783af07460ec41d983ad026e04e40f989d3187a301c5da8be7138e19fc0ba814d187602ec9fc49d38f4634f401f946b027204dc0f9820b191e0ebc1d183b107660eb434186871892274c6068bed177a4fe40ba814d01771ffc0ed80bf0176003aa37c6510d1551b626091e0a8c3190ca308d74a8d7042c0848d8528ce35d2a34c643007e48fc3e5810302120bd43e88885092e22a4337866d0ea22332a33c3af07625196092865d0609518e2e285eea8c30ebc1d8863d0c820c140928d849b0316e46c08d70a8bf222c2eb545da89a0272a2dc00100060a4c90182f6a8b3224c31454559b1a35e43a38741075a51546c754579af20edc6b954558e3a1c045bf54538ade514630e85d89b030ebc1d985b10b6e0a7c0498d80a89f16e4953544d8f121f3a6bfc4d3082235fa914c03f026e48a410e544b89a64afaa24c48b093e511e1f18d7aa88b48fc3369443910a1f42a20c6430cd950fe1358d72a87b09a46b9543b8ca24b129e4c5f9279150e61d386d90f9150de3fd8814a65f1d6c0fe82e3265d50d640f8882a867085410982c8a8631d9431946578cb6195aa17c6d90e194eae01692d9275550b601f8218a857161c90a54298ed6081c232853ca84f0b2c1668299047215aaa12c6930d6d508e2e385eea8431cf43a48632a83f1a4c0a784d0a4ab495410e541d831a1bbc27f541b818e03240165419a5fa0f02a0bc1750db20df29dac20927695056354833ca80b1a640a9832486d70daca025413829e1a4c267541190122202a07c7d50f854426884840b21fd503617686610629502e8918f5704d242621e1c20507855026136905ea80f0d9ca02c7690795500e2548148918f0e5c4635401a802500c832826921cd500e13b827120a150067748f0b04d63af29ffc11f00594ff6900802d05f60ce29fdc2ff07194fe61a5814d0d2a0c929fbc3a70db217dc3e453f582ba13729f9c6930d71047e091811f03e14fc60a6814f17e54fbe0c081bc86c30ec41b081c6a7db0ebc0c081f0a7d7146c29e53e983020e3a9f3c73b0c714e0e0369382a7cb08d416753e38c26035c22853b782a64eda9f0c37f27bf202440b53218dba4c829eec45526354f6e293820325614f660fe928b0eb649b440a83c0a4cb07d43cc87bb24c91fbe30992b501ae0b343f782370472101422953d782a61a640ed87ff0645059e06982410599037e0ba83a703ea4f5c0d380df01c61e0c3d58166a7af1ee43da87ab0f0203840b353d580a208ca9ddc61327754f4e16393d183d6) (ReplayFast.packedGroup 6 0x2ec1d783b31a860ac46a587031ac638c40408d571a2a48ec1ca83991752147c58b523b875e0ecc1d68ba5176a0e5c28f8b189c6302ec15883cf042e08341d783b3075a38c45d28397163206ec05280ad1a2200b40208139009a1dc43ce4e3181760ac41db83950732352414683070fc634443d18041027132b61d783b3075a2ec41ca8ba68fdb39cc6b59467001a51fc68883071a92352c2af8cdb1a7e357c24986410fda19b47188d428fdb229c3f6889f008a336c69f80bb0e8e07a473c85bf1aae022468a84ff037602bc06d8d4304b632b273cc7dd19b634fc05d8e67052139ce2af8cdb1a7e16e4a338d5f092619046a588a18e0219bc450888b24fd399e1588d429cbf0ac46d24cc98fae08c2648c2e71a9e15cc6b342e7a8e20b9a566c015004602ba173c2e7159a34d46488e67159a519c66484951cbd332605d80431991372608294809923399c1738acd192237226f4c82b2465372669a804328ce37246f4849528f5372602194670612325c72f8e791b920872648c0bb04a6346405d8253192237141848da2992302ec129804328ce48fc6da8c911b91399e5668e1c9cb7094c6d44dc98c82125c08583d5017608341d187cb0fa61f4442687a3110a11cc23a9231026e19b43378693029e1b5c285817703e61d4435e9227116a014440981db0ee201f42774c9b892e190491d42e7959a02ec18594690abe15441838c9b19e6378c022825504361f2c3e787dd0fd6336c6cb8df101760b9c06d8da9195b0ac41db82e485cf36a466d8d971be202ec106874105620edc152889905ce383c30b8d15011217bc96a80ae99370c1c05d80431936229c3ea821d04a609546d14c9b9a120c1ca34855f0c7a04641859467008a32b464d8cdb1cf219bc6e48d950e0651e46ce4dc99c0618f433787031b9237ac718c0bb076e0ac4a394dc9808a51e46dc42e785620b9a66dc3af0766382a64dd4670616046465680430176326c664c25528f532b6022848b195a122c02284930932274c72d4cad9cce12344e98e7299370c1ca34863d05da3724336830728ce0bb46e484931bd12b36a3380bb04b22b340218c9b061651a431e8307043e1f4444284171992336c71884930cd9328635a866c99372b3464d84171941326e56680430176096410f87d3105648cc6568417193532b602180bb04b2087c3e7888b0fa620aca3383af0766524c656808719a60a7c2d89495092a0f82a4ace6328a236d2656c4171959524e05d8259082e336c18480bb04460ecc1d68281196a32dc65783b705622d6a566c0bb04b2086c65d87cb0fae33cc05d859304b201441188acd1c42334c6cb9491856236a2669c3af0766171c7054acd817609642c987cd0eea1f444428acd19a616ba566c0bb04460ec41d694911c4a0c241428acd1bc55246a338e150d6a19046f183071be2348424b88d0a91f16e4467548d89d610a2a45c21b291349442ec545b86e2516a67dcce919ae33eaa43c61d0b5d2b0e16d82e31585521632892b69bdf1c142604dc99bde0c2c6e454838abe0a7aa40c10b075e0ec4a3383050ca6399aa3fc1090216351ca338d5ea8fb010ca3dc21d0cd21f4aa3cc1bb09720522a3ac2ad0546171c14f5471a8e215d42b98d4ea8e338742c08d66a8db1ff43c14cbf8aae17ba424c84910bd0f46a3688a6817702ec1e88cbea8db1f5410d546b8b061a2c2af85eea8d30ebc1d8946182320c12a2bc14f27e65156910816aa88f0b6c9e487e7117d38f617182db176938e62e292669c6b160c38d868a9c63336c35a8cb49c4f194408d84b3256d35ee1d783b10766091c124801d288d334e30e8da8997f32fc70e8d7b19a5382e043829e9af735ec2058e34997f382c65d8d7b081232fa705cd7b0822105c7054d838aae093a66bc3af0766333e2e88093053d330e6948472996700d410f43d1817635ec661856d0b0e16141d983b10a9a0924128824f075e153c00d829f0aa2007418283d100220f9465984111aa638f471c84b51b0600d471884330dfe13047134cb39ace39e46ed84a5097a397ca348d3487a3336c66b8cbf19a6329c6568cb30b720f442c8820b0c861f143e5821a998702ec66183b107660f9c90a920507c60044017848b094a12d41238cd31942326c6538cc9199e094410f810b034248aaa24c7a3027139a617182db176138b65798d8fa8922fda692ca7114a60b645444cf78aae10c2661cd25017635ec1d7874d03de0ec41d983e7242a48141f180110026005401784a5096a360c123824f04a2155c2ac829f08660c146c78453198639a40f181e9037e38c47168cf709d62d1a734c3ef0822313c72f84eb1cd1349669283e2a8930d0c1a58c2a9a4b02ec6bd81ed03de078c3a584a509ba2bb490a806d01f22a1267bccf71a4a068471854478ab20c12a1ec10b0c8211ca91bc5310186076a6e8ca1b068a287a6ccc43501b648da694c8530fa5330e6948e271b32330c6ab8dd107a2083c03c80530212361ca164d8f9a12337c67b8cef19f6326c6718ce907a2084408480530102087c6c3c00f0fa5360e3a381e9094a12d427f4d7b87620ecc6b9c59f00ca093a68ac5c524c113062bd923f24a2486205dc0bb1af613048f98d149a7b006c05740bb9b06361c2608d15017634f424c8d729a7b34f46c6c0430b0236261f0882d1b0b1f5491f4d838a66))) (q (q (ReplayFast.packedGroup 6 0x4cc1cc8ad6964b0e7c0978adc95b71bcc2ee47f195b61b2c3f8868a95b7153c2c18e6d1c9235d473147f1867e1bcc1cf812f03361fc464a871b19312b2e24d80430b0248fc3e7888b1596334c66d85b10a9e157c4e98e6d19a639d420985331cad274e2ee86f313a52b2e24d8d9d1b3e104c2998d9a93a71b2c34548a185623462401c0431b1119a62998dd286ab207c45b400585ce353c67180051a9635246a383551a220c346b7857d0c86200c3348d3f19a6336c6b585b111411fde442888c8cd335241868d6f100615f40228d4b0e8e0ebc3a083710cd204140898d5f0fee500c0dd81450e3e306a3fbc3af075a1c0c6b181bb095e2cc41cc8c068cd30dc432182f70fee1fcc08188530fbe227c3344803808a122c59246698cde1c043818d6b1ac64a8c6ab8d1509d213c423a8d5e86ab352c6a48d4703c607a4094831506aa06440e086cb096e19a43798e6713a635ac2bc804102120f3c05d820d06e216e4401868b0a9a153c6b385930ff2192c6af8d751aae020495188c10fc610d4007804d00b2100c6a947f985ee1fe43e148038082042440149d38082042466985831a7e1a2c1b888038c7a194417b8d5f0fee1254a244669896e04243348d6b19a6160c38d8d3f0d160dc431e839f05ee040c40746698212200c2d885b90cd1200e2bc84b71bd212544018d5e86ab35241aa848b092a126c6af8d630d96200e273853309a639cc6ad47f181760ebc1d183ad063a076c40e8ad715b613163ac83c086ab04246a580bb075e0ecc2628d3f06e20d543258d5f1a860ac45d48b17095a068c6b147ed8ba60a921aacd4b0212131469f837100820f3c05d820d075e0ec41d982f70fee1fcc3fc87a30fbe0d5409c92a31abe068c6ab8d6309e212b468a926117be2ea46b585b1045215e43e144c599a6336c6b585b10af237a21aacd4b105a215423a8355098a228c6b544c589d21c6c68a8d6309d6355a1aac0bb075e0ecc1d688a31ad6334c69f8d4306e20ac45d78b1707322e92002cce306aa00121abc11b02910d56262848b1a8e02ec18d833f075e0ec41d68d4b061e0c441ab8d5f0236194424387ed06aa34fa3f6c0450e8e07a466b89d30a010d5e05d831b0c96044c17a87f11006350c12d83b706ad13162628d4701760c6c19f83af07620eb43f68acb06a22f6c7188bed0cca35bc6e48d5f1a9612341cb8d6303762c9a718cd6b1a8e1bcc6a5831106e2372469f8d5f1c62192c089888902060bd2565c6af0fda0114262848b1a8e02ec18d8acb1ade2c9624984991abe358c08d89d2959735ac2458dc91abe192c089848d05ea358c3f981bb11162b2c6a58b2506e2399e69f8cdb0a9e157c3454b25875e0ec41d68bdb17c60e645924acb875e0ec43798d4b1c6234fc1b88aca9c6315e466d85b10bb937266b5848b0e8e1d040f4811b0ca2121c6e48d630a02335c69f8721075e0ec46a5870506e22f8a6e4c1bb1a962ffe1d783b1075a2ed65948be507262f72334ccdb1a7d13166a38cd31a7e02ec18d83af07620eb46a583559a860dc41db8bda800b351c05d831b19c61d1c0f480050a8615e42be8d6b1ade0d543348bb51a2237247188d5f098a044c6b184ff05ea34543fb8d5710a62f862758474976b0424020813724f20bd2334ccd31a7e02ec18d83af07620eb41a8866917b50d566698d3f06aa19a61b88d4a86ab0ebc1d88be10d062f7a002cd4701760c6c1d783b1075a2ed4002835517ce2f7c1a88bfd0cd219fc6a5839517fd19a619f831086ab351c5da8d11000a12fc6b783550952357a1aac64301760c6c1d883ad02260bd43fb810310a6227c23a866f0cda0d440a284b9164e142c6b140059a2202ec18d80050226357c2548e30800b344405d831b000a399c05d831b0c8619a2002c0bb063638c425f8d6f000a1fc44018d4304b60d541db8d4a9ccf35bc25f8e3187622b426e4c3b109662b4255ac16515693246117854705e92ed609487ed867e0c3a334c2f50cd21fda173d46705ce32446a78ce31abe1fb46b7830b061234446a48d4b1b9212547188d3f1cce350c05d83af07660eb415883b7174a2ed458c83970d0e2ef2733cd111a92352c7188d3f03c607a40e08d4901760ecc1d68d4305620edc25b8bb49bd301041d783ad07c220b441387a5111604e42ee81a3073237a2718c041075e0eb46698cdb1ad6350c2d883b707c220b441387a5111604e42ee81a31bd30e5c6b184b7180d1fb61738c9119c6519c6af8d4f0fda51a46888e311a7e334c6a58d6b193637a44524e3185ce519c6af86411922338c6a784930fda51a468883af07620c1400a810500460074718866f0cda1d4402080bb0e8e07a41d983ad1cce39e46b58d1509d213fc23a850510aa1e9409c813703e6231c6a58d4307320ac45d24e7985ce519c6af8c9119c6353c3f694691a220ebc1d88305020a00747188c9b1a95399e6af84930c8238c43378e6700821d343d0877b027211cc23a81910a16132c0578d630a664a4c6ad84011ce7101c6a94e67905248ca718c4930c820f3c05d820d113e22143ee884d08e611d426584e91c6249846ab8e67113138c605d820d0b62155c2a584050b2a354a3f6d4671abe124c320855f19b634fc7398d6b0fda38c4337889f109a11d427492611aae02042df8e789c63519c6af84930abe336c69f83030aca) (ReplayFast.packedGroup 6 0x42c74f4697891615fc008802f0c8217142e8923f0fa22214336866f0ea21f3c445820b0b620f543e587c5109a155c23a84730a5a132c36b84050f3e233c34b84b51dc11a5e34b820b00f249f43b883ab0bfe054405f822b07e61df439c479f9dca3cd403c83f30ee10dde008802f0092122c2e885c50b6219046548e99194a3b3475b8ebb021615dc10780791a3e0ddc3ef82910f3e222c3e3c8cf0f6712d4764479f821619041ea884f0f3e1f1c3bb84732462054405f822b07e606643d947df8aae16c41ea87e30fbe214c00787c708e6132c1f98d1c9a3f0bdc901944e9a3b1014761479d805e0124759810b1d9e33bc245879d1eb6347c688479d9a3a3cfc76780491d66042c677848b005e004c2e2843309d21e7442684750a86335c78c479d99de0124759810b005e1e742458d1f027134760248eb319de122c0178d1d1a7301ec08581a109d604e43ce882f109a10a469ac54908e9347e0d08d1d896a3d5268bc07b0b6e35fa3c5c7a10f1533fe67f81388f671df43d94d11a4564bb2682c4970c82042c0d084eb246233fe23a884d0f3933c62028ea499df326c1f14ce9833e48c266fc6e309f5336e2758c5899af067c915923e99a717142184cc38aae092a659c5d10865326e02385850559326613b90628bb316dc5ed8c971b32176264bc07b0139325620c902c992709c46594c918b6e186c2ec4c8f84e219040898cc319653236208901e97bf1bfc2874bdb80f616dc21348a59936067c45287a324612ebe193824c975b164c9ea4ba984162154565c7d510f5274e42a88a18f4a04da3f9c7430e7a1fc6342871c8fb31aac9fa46fd8a9e153421f84030df3006c21844c780f616dc26384268cd300ec01a8e8883130a6c0c4838886b3044c17b8359247d191e01f837102120a4c3f087dd0fea1f2c17b8543247d150694283e0873b094c10e428f89e24b1203ac005051e0e7403a43a391561af21cec5810086122c6c4428f80ea00141738cf31b9602ec690839d021200fc6f883a3247e15042a1857b1c42334c6cb8371285a0bdc11287f30fbe0a3a1d1cdf11b963484084803f09161f4c3d181390346386425b8314873b02ec72d8109007e0e747128df10432042424587cb0fa6040c3d182f50272192c0d18e15095a38621cec57f0c86087417a835982061f2a117c3590f9608742a1853f05ea1f6411743598fae040c64842f380460a7a178d3090439089e0fb939480ff044c03f41338b02010c91f407f8c9611d203ac00505ce01d46f88cf10086160403f87d31056089c70288a3044e381402185811a3e01fc3e7888b092a127c6fe8e090ca204cc6ca8cdb0b62153c4e9830e8267347c24f8e09092a37f432882271c0a010c2c0807f0f9e222c3e587dd017608342dc85dd0de60c3c365868b0a9e04cc6fb8e5f113108a691b887e844f010c2c0807f0f96334c6ca87d70fba02ec1068e0304b2164c6d282b1113208c46fb8059011217146f98431087e104c6fd4133892a126c6fe8d751c0101fe05d821d04a6369203ac00505ce078c0f4813319e633bc66f81bd00861604084923f0f961f4c3e887cf0faa040c3d1881111160c3c18a822905ee18f403a8d0d0d96160c71a868b1a0a1bcc0d1839e80eb040c08482f70c7a152417987dd079e323405d820d075e0ecc03f8ce919f648642ec86f30d961a2c2a7829f1a1201d42d38771044e2eb2114c109079e0ec41d983ad06e233a467d82f10272125424d8cff1a0a19443658e351a1a48641ca8b1904522c9a178c37119f633a408483cf07620ecc1d681a3072e0e4c68292191a1a1c6c5f68bbd04530bc405d820d075e0ecc11482270f861dc42d8831d80ea0a7a099c00505ce19a4099417b86360d62099cd21007e372c64980bb061e0c543f888a11c4215ec91f87cb0fa61f443e787cd0fba040c3d1888b0eea01fc6cb8cdb0a9e157c6d4868b04a61abc70e8593290d01fe408833f021202ec1d183710b720e7417b82f3051e0a4c37e86f90c8e0c7415882b9056e01fc43f813303b607cc0bd48a199a6160c6cb83711b52042405d83af0766094c158942d16b21f2c1b48103191e1a2a3f8cd2101760ebc0f181e907661bcc3f88e2119a61c6c6cb8e1903820dc40d19491162d1fc601f8c930af648fc3e587d10f9e1f74081881111160e746cb8cdb0b6236a42eb86498c3a38721cec10901760e8c1b885b9051e0a4c17b839d073e0bcc2eb82b9056e01fc32386490eb6066c18e924a8cd3010c2c0830f062a48fc3e987a30fe234744508acb093619a46ec4b258b721772334cddb082619a2565cd1d01760ebc1d986cb1596377c2c18b250e361a2c3288dd71b42042c158813917520e5c5e84b259a3a02ec0f181e9076637640e081a3163e0ac46d04acb85161fb2450c0430b0248fc3e9882b15960f823f8c0430b0248fc3e7888b0f96040c3ee8d8d0fe2228468b8cd319b634e42d88d1928a234d2450c37111420a3c146854915b7003417b48a1914202ea0bdc37110220e6c0fd87550782207440a81db0f92043c03f86d702f51fc60218581247e1f3c44587d110221f4c3d187cb02061f7419f80bb075e0e8c084849509362b2c1b882f325460bdc18e85490c7a0a3c14982b1056e01fc3f88adb164a1bf4099812f073607ec1e08819103a1eac0ed816f082e325a099c3af075a)) (q (ReplayFast.packedGroup 6 0x7ec91b527d83f61f7a79bcf371eb21024794527b80c6136c20252798d2a05349255255865a0932921c4b526a948ee221883380ca100a20ec3ef083a134442c8832a46f4fe4a1b83bca4331cfc3a486810d9d47860198ec08fbf0ef43ef8818a34b0fbc26851a383d603e28bec411082e45f21e5c2050795461e0a68d74a2f708d419d51758d2a1af285fc30703793cce0c0838c9e5b1d5c34a86210d7a3c7e45788949e37032c1634ee58586185275dc1dd03ce03e275bc1ff03793a7e22092669d3704e4006809e85eb042417a4baf8aa215341938baf1cf30074182472584261c926afc45d1abd39d62bd948a86b3192c1ac4e73a8664eaa736d2a9284d399e3a293e6994315c46504d058922341266bc03b19ad398e2fc94469cbf07e49c14e5b8eb64cb272bc1fd266538d601d821c9c6300fc10e4be189222f82674c03919d1385601e83e0992315bc6484e0985c64f62702c1fd26d1367622b92f48edb1db41e5415982b236725d6c265175919a602186689c030e5ca0b4dfd8952512a4e8c20327d526ee0fb936a9357080c9cd48d5879e4a9244cc20f1131071e1d681c690f7082c43d434986921a5446a44b3896650ea4abc1dd03ce03fa401c803135626ec1c9895693570e541cc8932900726ac4e88397126d1ece2c0849b100509d624b87b284cf500413382751d9537ee278843282f709540bd4df78d2a0c8a6f9c08701060b2a6f4c7490e8a197c5b24ddf80c610026edc1e503be06fa6ecc5970805375e02f81f09b3b08ec19d4d9b84e609e4a044d999bae36646ce84111b3536666eb8d991e3e10347924dd79bb236746eb8d9a9bb3366478d4dd79b3a10648ba4d9b9b36461a6cec4151b39374e6e98409080e473a6e9d1b5082646926e4c1091a6908c62c982309b3b105c20591a29b371064207917a9b3336647a284091e59366620984071e65365620b840b217d362692a80729b0b02ec12b8253195d35fe06681f09aeb07ec0b5491f84260f642cf926a923b247448f856a9adf07dc0fe81fb1429358e438884e9abf17dc05c881d10361e644258897266a03c26adc639050618141274d538c1615aa6a5c20708ca03fa315c17303ce18aa6a3c1f726d902f605c80bd0f0e02723d9c03f0f650bd632182f497c3042c5f04d35807e48ac10e437789d634d41bb4d3f841621ec93d8898906320c43e94d39a4f64a8a68fc58723c134762d6866c9a23125c33648c391861342682c1a30e061eca678d4430439336e2468cda999b0c9c1234ca5812e0a9a435c03b10d5327e4178bda95af164c028826504610fae02483ea959715d4921407f89d601fa467c6b7118b22bc43e47b38c821ecc91847798ef61de2461c85d0f0522961a99226914316dc275842290a7161490a483d8b0a1f8e25a83e28183228441640bd817a03043b847df915e1af23bec2e30ef91f1e9ae87088f674b74337479f86720cec17e879d847a15aa1f9c3f309911e2690a80f88efb1d6c2fb81fd08b61dde34b83c08e731e243bb470d8eb60eea34bd2f9103517fe20083ff0022153490244898236120a1f9c3dd09110fc62e2842c86fb1a4c0a7875906a20f0440c87ab10ba22bc0b7829189a2054620886bc82231bbc0c6838e817f0e641cb8ad680b7084c140405780ca4c42007ccef0f3a016c00780491d32042c320848b005e004c05f8ec5086613a423a88550f4a015a05fc0491d32122c017815080af48c40d087b2801f016c3ce8cef017e0444007857f0c82122c017801325da34443e587d30f9e0684417884d0f1a222c23a84e9086612d479d85d91a2e3d0a007c02f017e1e742bf8cef0916044466b820b0c820f5443d88a90f961f4c3e8884d0f46221423a8473246219bc336852d029e06640c981a10ea21b5c349870d1186231442e881309a213bc03d800f00ae076c25a8ccc822302fc3ce857f00b61904677848b009200bc009923f0f96213423a84e908663a9c27581108457361442a40bf8f3a33bc024810b0afe1904245802f247e1f44442866f017e1c0c08840bf8092042c750405b8f3a33bc024802f0b62016c05f810b1d323a9c43c87cb105e0ddc088c4b51d5902fe677879d00b619042458049005e004405f8e991d4e082c2bf807b26e2155c2d883d5109a1f143b8847309960fcc67840bf8f3a33bc05f822b05222b2c148857f017e08ac02d85b10c82122c01783d510aa1f0c23981110b220fcc43d87cb0ee201ec79e41118022155c265840500b6122c0178f2b1a720442148c05b0b6219047628291109e20f43d9837780f65232148c48b08ea13ac3d9422b8416083c76685c71d6d02fe02d848b005e02fc105822a817f15dc2d8864107aa0a4405f87c4852300bc02d848b0f9621ec115cec502a334e43d940bf805e016c2ab8641091600441ea884d08e6132c20280bf0ee20fcc7958d05022312d479840bf80f60fc4795405b8b6219042458049005e00441ea85c50ba20ddc17681111d323b3475b810b0aee083c03c88a50fbe4a9c14880bf00b61f1205fc8890f8d016e1ea884d0ee211d42398151017e08ac1f9925d1012016a088c37705da00bc024848b0ba217142d8864107aa082c2bf8697247e042c08887cb0fa2328c64f8eb11d361f743e2888511a249f4953866f0cda17fc36c87510d222204404837c86ef01241bb86970226) (q (ReplayFast.packedGroup 6 0x2b1a971d52100593e163a6950d25c6093a5e4cc2b05ae2f226e8c7451f0a17ac3f88b6497d304942434bd597aa2fa2620d5370549230e34c83ef02a6230a53ec7450e920be4a6d838c94c7311c16d8bbc8b2b356c545405980b21652527ca5f149e298a532ca651ba20d441a58a5e94cb29f4515834314c92f5616d8b9e97a701b4a464bbb8a4a4d925dbc7590eae29ea47bc8f705b223a25d1c74d0e8a1cfc3a482a50e3a085433c8d5315c7172c9084ac785ae2e8a527c2d9149d2a861fc806695372f1c16b8c2894bb297416c8aa28fbf0e643ef4a5795422a6c52b4ac385b229c2550caa105b60b5c6204aa1976e0b8c5e94a9b94ee0b6454d4a5b9542296c62282d717a9296e52d8bba954354e45504a2994522b0c50f82d9143128a65718a2905ae2b1a923c5b7248d54e652d8a7caa6f021c0575535802e0094057553385fa197a69ec0111a7954c609e81bcaa5f0854151552d80f65172a95c5e90c6954a648883451211273e19f8280934b273c1a189a4aa4f0be40c450bf830242fc1c655258b0617baa91c67905fa0c42a90c74d023b04749ec54a98e8a1cfca5440ff840e033423080feaa3f1d6c1de551d82960cea4e6c08f2a11263e50789cd05b2263aa8dc55d0ac61852a8cc7590779544e1ec9512aa2f0e5459755018d0e1c7a310c5a70eae18826adc73f2a2e5404144820706ba356aa80d50129ef545c9cf94bf0b821d34a7b82071afd545ea8085c10c5a1184a7b431f829a0c7aa8ac2d91791544e1ed94bd2a23033422647df8eb21f7aa87c0c900cd49f63ac927caa1b0184a78550b8e8a0a949fd9508a7fb05649fe55098b960a7aa7fc7450e7e53fc15287f10e3a085433c94fd0042354aa83c1ff015603e2a82c59707fd468e0ef91a2a9e71534a795503895a121aa80c2072a02040406494fc9813311c59e839718115406a7c846129ff53dc2e582a4a9fb0a0c144835d29e120ce90a8832a9f72bc416c8ac49f0b19e47c254bf83be52faa7cc4650c6953de30a94f58b320a0aa79c54f0c294ffe3a6874900ce13741ee93fea97b156ca5e54278e8a1cfca1354f18e9a1d1439f94e0a9df172421854eda32a476c20491b0a9d7169c8d7cf51235e102c8c854e98e9a539e042808303e1539602f8402a82f1a4c1f7941709a1538e32884faa9c34b0c12754df8d2652d292ec2ed24b94e7e0ee939ea9bb0be495e94db83ca0ce2a6cc023029137a625b84a31bd153461a594d0a9af1494a1454d58a4650a2148c3510521534e1a894c2a99353243d354d18ea207cc09786652981533e2d383a2a9470d6c94753418a6250e2799c1f3268126661808f32922324441a58998a7a70854109821727a5211e10b833c906b1d240ac923902ba3764a5184dc899b0d9c947441b87de053c9a288470f5620d442e81690836125426654cd8b2e48eaa28c01f0805374e6e99450a99703f49d08d98a99305dc3c054c78ab2157c30a4291829e1a4c0fd8759073222c497a881910ba22bc148534b83e64d2c1de54c582ba139aa61c12f03f60e6428688b12697206440e87ab0f764d2aa60c14d0d2a51529ccc301273152fe0f581008f7b14343de54bd8ac21852a5dc12f28a952e60c082f9071952de1098217066d4d2e9a5816a90af1d1439f871c8943504c250885710b552d6a1c86d9072e22f438554b390ce2202405ce01072e05d44054d538c1e354aa58c301071952be3a886650d7152b622c935aa9571d349098148a953149c39043a38746513a8bac5a722e9529e0228148a94b0bf419b54a3842e0f7432e856aa3430d941e2507d85fa0ce2393d07d081641da1d1c69310b20e8a35fc21504263c6a35dc6bf0e4e1aea133c26704e650028b9cf2b2342105c8b954a1872a1b64a4fc6650e15527606c81f0a937030c9adc15326b51ef638587bd035552663498228a92f20243e0437b8db20dea6adc1010192356a9adc3ef0d324d6a85ecd952179525613582531db1374e6e99199081a45faa49c27704ba09a482548339b3220cc141521986d24862a48c35d290d148629093188e731ce404f5455a8aa1ae2a46c0eb26a2397aa45c33f0511521e17c9238a903057419e44cf82a6133a796c23505013c7e2d38f2c8c43188478f86bea8ff1eac0b4547b85f20c529add35b087951e60a7944f249f493c0b7547386ba0c5a8bac34522e951a611a945f86ba0a02a28cdd32311513e0a79436a8970be495e5449a0ee09a47925089a11209dc1358ec6a88f079419e5443829a37daa1dc50109f6061c95b5089a11209a47a2543787de1a4c26854278a661c7aa0bc1d508794eae2d393aaa0e3105c2089070a8230d941e5540980860f82a01d21302bd4fd634a834b0d794fae3448588a7cf4ebc0b553d9824207c22cac59507e94f560c68185090d48860b792210d714f2e0ae833aa7630d9494753ab8eae23329cdc0430439332666487caa367199435f51979eae465c20591b2a72b140453c5383a8be1f3a9b8c1f7073222c29b6c20701f14dae08f8486a6d305dc9d893caa6bb48d421447f18e8a1cfc3f841718d7e22d43d7816d82e207240b6534b839e06aa99ad3670db25042999c1750db249e2996c49f1b194c4620180d3058d4be63ac92f583f64d2a96ec4b507c94a9e032824aa54b3ad412f8ecaa4ab018492a52238d2a488c72f52378eb2) (ReplayFast.packedGroup 6 0x15fc0d08274906729cc4198ac38196541a53ec75b078120ce539883314f3032c9b649a5868a0d445674911aa520d44488483394e6032c35f86110c1220cc07b80a901460a84a868f1b295608dc4d28a7906d219fc18b4a7988aa174c3a2873f0be227ac144833f0a661c7c330862113cd189e3ad8626906729cc30986110bda20ca539c5eb29ed299e08c814894cb102c7d64a638b3215aa52fc85d0f7128d60f993968c471d6c3114a2b8e7e1d24513c67f0d9d288e97992fe8e5b1cb41bf479f86ba52dc3cf479d86ba52dc0ae93cb20fa1e7250fc1df03d603ea50ec29701460a9a50dc29527d10c0614a83012591286604b82a2942b0c1418a49cd852a0a924d2c7450e9200b4a46867906060c5408d865e93331d1439f871d0fe219e495448eb934a249a474c8e9072a0e6459a48e996ae0e4c60f47ad946629fa30fc5c9088210b22cac74d0b960a7c4e6808b03e1037e39f859501be23a42f488eb25be1eb44e1861e91d7165406f88e90bd223ac16b87ad1312187ea9786050c061d1430f856a91d7165406f88e90bd21eb46ad952f11d623bc5b248eb8e8a187e4cc861e91d31eb415645958f5a165406f85eb055920d61aa86ba8b2b165441a873f2342239656f82d71589187e151861f2a1120d639f91a11ab6165450a8a2d143e0e646b78a2b01be1eb44728607144614c43a88a190756236446d86050c0617c43a488e906ba29f42b5907d106a28740a58a2502ea1b64a4c48e59ab6287c06f8607144614c4515875114320eac46c88db0f5a17c450d8a650d2a546440a87c928721b5c50e8a270c0a180c3a288e914c5165639f91a10b2a239459b82d7163523966ad8a370b2b23942ca80df0f5a23ac533952f13861eb406f859511ca23a44758a670ea207cc30386030be20ab4151862d14be0a7c009802328be28d41d580b7184214c4601933317c928d6156862d14be07cc3038ba517662e7c51a83a702ea14c405c814d292d299e0f9835105ae0e6445888151312261c40388e9146929465e184df178128d615682a30c5a0a2c52f9367174d23ae61682d7179523a62f482ac91cb165406f87ad1ab62b0c22a952b17921d4452888e511d623a43038745055a0a8c2e9828b0bbe297c53389cd146923966ad87ad01be165456184552a562f2452881f306a222c440a880705460a2c9b38a690f5a0a8c10a80df1ab6165456184552a562f245288a3b14be2eec4724a5f8c0a180c3a2873f0ad64e64180838d03ba14f46f4852a94a31d440f986070c0a180c3a285f114660e6451d88e914a229cc4758a5f0ad60eac0618531273254fc53c86d724f12f266ad8a8c9587037c3d68d5b151a2b0c30382ad054618b48b18f9b20d6177c01d886b2a5a455a561c39914e129b61ae93a894c74e642b54a3b86ba29f22cacbc90b290ace036816c81bf037c10187ad055a0a8c2e082b3053e187e00d94fc85671d1485f828881bf1cfc8d0861f0f5a356c8f48a3b1ab628a4159861f1ab6296c3d68e6914c6037c6144a5d8a1a4c1206fc35d14fa07e48f4874906a20b5c5908bab29a60e645e788b1102a201c700939505da04a406f441d80da11742d38693029e107206fd2390672295c0a5852f01bd0ace6ad91e90c3e1eb41598a3b8e920d7415682a3296e29f42e085ed053e004c011945e8567356c514861f14ba356c5eb8a5b176e0d7453e8a33158629ec51d8a5914da0d4445893df02ea1b641d385f10e9238049b382ed056648e419c8a57029614bc349924a9587356c56153958e920d74a5b8e0126ce0bb4145833706260a9c11e86890cf617042b54a35a6ce201c45e942f0a0a142c9ca4a33946628d41cb8a669e3f148c38f461fa51a187c54d928d1cd1187e6ad928d14b6531478f861f14522edca7a8a4ea98b356c51d928d14f628a452d8a4f029a0d2c5dd839914ba543454a812f1aea1e9c3fd935327f13c7e6ad928d14b61eb415685d3149e28a41a58f1e9f0b045c0a44bbb869654ea563c6790629293e5638a4e8f5b1eb43038d5b2a6e080c7c28bbb298a54da7c2d5370f5a080c3028f85298b080ca9c4bbb8c5a4d945dd81b32a865314a74554384760a0a98cc51b26313e16316936503663e12a9cc0a52a71550603685331d5953a63a694e9293954fe53c8177146928ce1ca8399146511262cb844907fd1eb6a9b873f0f5a1154101853d03664c6c10180a52a720a24a90835d0a9a3e167c28282a9eb4d4c4665195a31214cc8ca4ac39586294a3d6cd5b0e7e54dc96f91e929ea1eb2a9ec4dd09cd53d6a5487450e7e149c38f867929fa53d400f948c8f5b54f4a9b8d5b0e7e4b7c1018a29014a1d141449539067e0d742e982a1158e4fa439f92df14b61a5404b85f11e3e298c3a881f900da397c3d387ad0f2e03ac0ec80b728722eaa78fc5f11e3d54f6a9b8d5b0e7e4b7c5148a5b0e7e4b7c52e8203014a1d14144833f06ba54e42e982a127d2293c2f88f1f14f629b41ca953ba6a648daa9cc28906ba0a94a848181050653d47c24e3d9c7a54e461c550d8e8a1cfc2919500a8bf0d74a2f823d0ad60bf4a864bd783f607cc51a4a6394c60b5c5eb553985ae2f3a52aca5514e954de6ad953694ab2a5416c8a54aa6f34f4a7e55218b8217baa86c30f062219ec0a454db85160a9252eca5d14fd52362e08bd58bda15aa563cbd505c6))))) (q (q (q (ReplayFast.packedGroup 6 0x45daa4cc84b282d525e3288480a92b169c35e491192224662a28c55d28a1524e2ac94e4906720cc87e9121093e3fc2a46c49b21f5517e2838665157d510e87e84171ded50be87e9115092a3fc29ffc1e103ce02ac75b95310286506a9efc04907c94f2e16f85f708ae18a29ccc7450e7618ca9cbc67f0e454e5642587e8a7031d9431c413b8b0212540859228826b04ec001813484af082c12b80511b0f361c10c536b84d247ba589c5b728a52c265848b1305b22c32585c39516154d160d081a51fcd4cce2c285ee980b2ce4602839718693b965868b7f072e2db25aac39516a909d62bf82748b97172c77250af837642ba7d6c7611f5928ee2e98a3aa3431d8c8d0507d8d4a41f2953c34b28854a963009344a3df15ec71a45218dc61482884c6ab27953a7e2cf92a68ff3172474f40bd80ee02f2108c2110ff143e622e9380a1973c445c14fa58886376276bc2df05b22d725cdd1091dae2e6c6154ed7869e0d4c56f4bcf840e14f25cdc34d15e509ee13d87db10312b8e5718b0e96c730a460a839316912b8e5b7839316ed10b62e4842c86030c049544a2b8a1e209e4388826943f125c7d24911a3ae125481e4449889243ba419c8331fee12647f44833893a126c88147f198460b4416f8bce8893414c12c90a884c3112413082ad055718b407e4261855611241038a6301fe28aca63950d0e92139c13094a90a4e4c6c4d591f523da170448892f309b909861558449040e298c07f94c72a3652f43f88261055620cc224820714c603fc51592870e92531ca8d94bd0fe2543427393cb068e1d1439f85f1161e4a9422a8533284e1c8433085d315c62df450f8b9a95c718845c44a1f96c60b6450f47f18b3252343f84a1f83ee4b7a155c449040e298c07f951b298e53cc94388330e8a1cfc571871d0e4219fc29982ab0b96287a571c5c10892081c531950d250e20cc3a687450e7e1d2430a92c3254a509c33f84e706da05749994a63819603e24ccced723de09c412b90ca8fe31d1439f871d0cf21fc4419899921f2455c0308ae2943f1d2450f951314c64cca85bc071216d4cce999836ca2af16641244ae38e9a1cfc3a494b70676354c2cc8ae30555188e3118a7c9da3455c76852dfa5be29f29a5c2f9259126164c28b7a9dcb1664772533386120cf2868cabb16ee0d0c5b35065825e4d2a7abcefb04e2418276dcedb21a2426412b8f569db7419476682591db541961389064a5e7165c2218614a477166491d8be88c474bcc3114f95a5be4bfa742ce85082e3e52982d0e725c7439420b8ee89d2b01c40b74e8b9d16102474a51b5882e102c8da437d83f60df296fd2f30c4d3d3e24c848d1e9d3b5e76b8ec904b23d42952c44901f93e1e7bf82571f0d0f1e10283c6a4e712646c64e819d02096474a4f739efe09947b951efa12609948245163842a0a928abd493292a4a928a3cb5f16f20b645ca514184820db276cced906d944ce2be909aa2132aec5c5835116ed419682682652131299e18b8a670621412e18b8ed9864e0c5275ac57f224d09861308ed31d963ad41318ebc9da73b4c13782551db13b4e7698f0a84c3419413c826104da412a4ccc6bf1331419685a904304ca419285ac27104ae42d287cc59904953b4e12c8ed286af12a41ab50bf8bda1fc285cd0b91d463aac2498eb2a17342e424f84951e9d42e679484971e4142be02284af06ad3b468578ef91da23ae2857d0af24e64102857c27104ae42ba822cef904de3ae2768c27104b23b4276ac8851747190433749cb93963c5c75f82591da9272e4e5906f04ca41124e5c25704e242e2224c9cb089253e24e5c44913961d1439f938a96e716a441a49cba4ea2dcc4e5951b2a26028c22487f1297e4e7c3a687450e7e2e8ca8592c32a1e4cf24e5c4490c26183ca8989ca96e711241ec859716e6376400f87f113322e8a5b9c59707b2112430989cb8fe22e8a224c5eb089126165b98393162525964b290bf13960b544c250bf85be0b444c6496592fa256c16c89649f372e241688bc697932f247799111082e43e25e4cbc9082610647764bc99df2105487f4569a97e4e7c0808d7f29c911262e088330e8a1cfc103950d08921a1438d86790cfe14f415080a9014603d474f8461217e15a4a1d84fb07ba2f2478d951b1f3515a6150891122121afc78d92a90ad21f642735109814602a42e0874d0e8a1cfca5e951b0c2a4b0c7cd84e697d32fa477c8eef08123bb25f4d1090822105c87a4449aa1a081c3a2873f0e3e2fa429984e302021124a654be98e8a1cfc38f853317d142fe2cb923b1e3618525f4c7450e7e1c7c28c950d040e1d343a4939f297e49d40808d7f2a26531ca8d80c91bb24cf4a9e811b17d20c5280ac7450e7e1c743f8867916c92e961c98ba49e1344cc784841722813eb6291853c9f37055c9ff4f118b5a16ac6374e01a02e10547574d6f9ade3c5c78684131e2135be6b78419082e451a6b7d14d082a458a6adc21725c5197632e8be8983f00fc7514bd78af608725e4c21314c528ee2bc907890672f24304860310660ab405182a5042a0a7c6e88a3b23de0a0a5e4c83317920a941618282979320cca7f46978eb61a5c9804bb39692115c5a04ba582ea089a5cfc12f03e60d2ca6048358eb220d41e04b578b4e18a2488c74d26d523ae48888ea966b40bc249901494e7) (ReplayFast.packedGroup 6 0x101c298852f09c63132223c531080e146c5a08519251a101c64d86610e6214c40e981cd0e56145c6108c5515d255ac625440d8a3218ea0c5c18b29b1101e25b876f0ed61d9c2978455080e122c26f922518ca169c6314407944a12dc29a853b0ede1d843b58767081a1cec64d86610e62074c0e6872b0d16161c5358447080e134ca0e8a990fbe29dc6388c291692534c5784a9998e62bcc6158c5d11d24eb45a54a778b4e1f7c70f8e6b091a3982223cc9b096e1cec3a0840d144a1d9c3b587610a6a14ec22a93b314d61a2c2c38183088e101a535c52f18ca318c62b8a6b19ba060c8fe8e27038129ae2978c670a1a169c7354a258a5a14bc63084b70ec22894357840d1936137caa8868a944b12dc3b38c6a881b326c206867b193512de64d8a25096e29aca8a852f18ad29ae53b845d09c6326c51284b72a2a14b422a8c5914d6316c28c83ad2ad129de5128c9b096e545429684e315322bfc5498c8315222e4ca08852d09c6320c57f8c9b0cc21cd40e681d70e56115461b8a772ac12a662718a250a3211544e8951515062bac62e87df28222e0c548c5ad2a891f7e5758c9b0cc21cd40e681d70e56308c3ef8a7786a210649104a25aa2a11545e78a2509be2a0c22a8a2509c6137c9da951514d7326c3308735039a075c3958aeb184631740368a6a944b11549da8bcf2a2a326c33087350a5a07340eb872b0a5e289454c8c3f16063204272806d14d63212512c4550a7a07749da8bcf2a2a326c3308735039a075c395852f144a315c6128aed00da13946328a6b86a24882512c455276a326c3308735039a075c395852f152229dc51284e5094e2a7431d941d06a229ac93e556f8916139aaa8c5872aa1193e327865123f955a6303864d2ad21a2aab6c18d0dde0e32ab5c399275955a62c18630aac715542b3868aaabb5044587527da442106493e53ad8a1a4eb452e5455825e5152a8acc9b091610365969550880f101c209840d1c1931ae2968c6aa9b3061c01652238696488a9c9d3930779352e6a5856aa687112c226874903d6137268bcd1725d94c960c69342a42f4fd490b92a699bb14bc5a246eb8a5a14bc63046e78dce1bac2b547df8e6a07345758c2318be2d0c1a887de9937536499284df09c611549da8c9a998354546374c9b99360f8c6608cdd2aba387c6118c5d15d60d44ab155678afe123c3818ba2a64b1154660956529b24ed4ab392258a5e309462b84e518ca2bb41a8922500da4c945425567a9b2330464d8cdd09165572ab2c5310a5e3132ab1c4152449558626f852d18ee320c57f8c3706a2489403693251525101e71b84071c3d55160389544aabf0334228555d9cd6126424e8e1f1a6e556e0249206aa8b0d4c912c735039a075c3959224888f136c22381f098ef14c429684df18ed5366a6c8cc1082a3352a6cccc119361f8c70f4d77802e00a40a44d6180265362694cc931ac93476694846e885714c429680810b7e10aa660cc9b0826106465e9205242a0f8c64e800f2ab1326e66e95510b0a326c73b841919b1326e66085511a3a398464d8d6325ba39aa68ec4a507ca005466a92b7081e134c71b4ccb884655145ef4cc1883210342a68d1d2ab20f940088cc11aee332a68ec56d19360f946b092dd1a3955662528cca9a3b122c320846f10aa21343ea889f1ac6347425e8d329a3b00fc68e4d61a5ba12946b28d631ac1555e00e8148aaab37f473255538faa4bb273dc5310a5a39ea147c4af051d2f7e2968bde88df14b4297864108dd5546aa8841508263352aa8ce1f083232f268ecd1d043d358e296852f0c82123caa88d6308dd554629686ff091e143aaa7c49717525522942c52d0a5e124c32088a3250a11ba211c5310a5a16dc211554d84de38c273dc07b0849337673d8cdcaa97068428855498a5a14bc0858470aa8f1094aa2c82f10dd51561a8945487d712f41f54e7b883239ea214c5b708510e762c0839caa871f54649553f8e0215dc2eb553b87621a843a7533f8bc64cfa452c1f900d62292a9cc2dd0eb62922659c0931965436e0328ecaa1b31a7c3675071a3ca093a761d0d921b6104476e47279d8641c43934ecb8b3e100a761cecb1d82102476154458afe511232cc0d30499195632c86550e9d41ce2479072aa6f124c846552d8b0a4812067c0cf05954c56255931ca3ef1d4436c936723ee1c2a326c64f0c9a1d3a960d2610dda17441c752ab85ba07f422c9314953f04f40a192d894d72a7c1ca8a6aa4a7030c9554b61a5821dac232925316c154ae5ab87330d7954a62f586348d371a7434d856aaa370f040ea88190f564f3aa89c1fd06861ea472f4bd58bca2f52a85c76906ce4962a0cc1fd283203c2a7fc2e314f953f622f860729f31dac31c54f7829e1a4c3ac83c110321eac42e88af1aea504c24b86b887971da41e553cf83f24f3a978d2f114f9352e012843288ff11fc2814b618196352a524c5f9016e43e251fca3f16c2292416b8b7a94ab38f452a54f587fe5414a79c59b0e9d28fea7982e305b228faa79cb5b05b6290aa74c057059a184ca8254cb891a12648eb54c583fa0efaa60c1fd0eb6357c1df47e78bf20afc3f38b56a97b470c8ed84eb23ad2d5e3ab8b56a933141c23591d4913717dc3ab85a70c52225444d885d293103bea0c80ee9e2745248b484171e2552ae80d91a70936)) (q (ReplayFast.packedGroup 6 0x702471c95b05ba0b44471495b91c20b5c4ad4fab8c0e112a481c90307ae23740368fab23563c8c24a8eaca35712442468ea29f570f5c1ee8eab1e92126c7904bd387ae0f641ee917922ee124480748eb87ae0f641ee89e313ae277c23583ef295508be1018019004e50a47d587bf012e4d9422a822f005600841ec83dd11de275c4e180b903fa46ac4ef84e30fb224644ce88eb17a546ae8a889e300560084013801907b20f7423583ef1e5e01b448c515183064efa7d5c22f040647d44d592b11f5600ac01080270032278c4f789af0a0e45441ca87bf187d45461eb83d92296454c2058f149f57185c1ec83db07ba1bcc2f5937d13c6275c26e89df08d60fbc8a891a71f5646ac8ce8f2f0062176c3c7809ea3c7035c8f1549b85f20ce2a4ac54d0ab20ac2a40c17d027a0702315c3950db218aaa36c353069e2b9a9a2d345171151563a784f52805504638c87130e9d501e2c18c1c94a710fc66942d394a62ec41698a70a80719542435369a6d229129f0c2f906794f66816849523914f5e23294f8a76725ec4ac82d912c517062e085c30e9d4da65bb82d716b94d8ea73949c997f153465f53458c2e44cc1718a44a66f19e4a3552af852a0a8a93ec2df14e93076954856b0b8e0b2a604c5c10b8e4bea5aac6810b112cce6048b5516660e6460e4b5587262d5261cd3bb29de30e2927c2df05ba2a22899ca7122662dda912c699029e493c99b4c398bbe0b2233ec651090d19ce339867d0ad52a5654a8c391729383e9dd85de98730b7461c4bb985c20b8c5bc4a9b95362a2252cc55f1c1d22e645c8bb914b144ce1708c2894a70b741688a5297730b4c1688a7a94b3296416e8bb8a17f132c23950a7814a35827cdc60901bd3e2615680870549041e0ca810702712b869468ae09ebf1cf43a486389daf17ac1524e25829e493ca0f4e2181960b32677ccef07c9118e066860708c6113a70ec6ab29013866278865c9c1f0a648cd4cc3886633dc6614df18b9a13cc2194de3887e436a67bccb3256a10ba37ec6fd087e4814008801319ee100a6e5c641288936a627884869b2f1a4ca4a4d4f829a51b49534d2187264c0268bc34305b24b7a67fc50b26d133ce6798a4d05c62dfa679c2df05c229fa678c1c127ae06f266ec3e90459027e03d81a5013d332624c8e149977195c1824cad8aa217ba180d0bf0601329e04b82ac994b01249b141cb8b023852079c10b19ae150c67f40ed81da072c0794c9b8eae206440d88af112e54aa642c3a9029a1e42641c0bb194e09746a14c7d83ca0e3263cc75502ee142c1134c778d4a0bf419e4c6b87264c040ba93e098cb1ba4a584205840a501a5a8c57b16a1318632e87d8987f270c4df802c9233246448a802c82db05b43d4c1fb0f5130de2e28432986707eca7b4afb85a22bea5cec2d917e92e4ea0181f097232e445bb8bb105aa30a25c8ced71f352dce2b9913296b700ec91f944d01352d4601d8d169647158c2aa85ee962f15342024adb87661dac304874e8c930ec40aa93d906731a8419c42ef85f60cd2172c2df16e50ac65b28632845f117c9b2422d85ca0b9c6e58da9045e0ac46cb822d1c420ebc3a6874107663874319861d17560dc46f842e5845e08b4652422f9a9e36a41178cf305de0ecc1d78ccf1c1e08b471085b70c920b92177cda90176094c6a742e58af652248f7422f845a38841d983af199e383c2db80971be2353c03a822f1b5202ec129822d1c4215ec10d87cf11160ebc1d68e750bba0b643828e1903762cdc146c397180508be6d480bb1a9e094c6f8822d1c4215ec10d87cf11160ecc1d78ccf1c1e16dc65685dc845b36a411682b1054233cc6d480bb1a9e094c01d82190fa61e341d783b30562333c707807b013a36a40718cba845b36a405d8d4f04a637c411183af07660eb41468d97199e171c1508e0f053e33cc1e9807b045e08b46f183b704fe2d6a117c03b0176094c1d781e307660eb46908fdf033e086458c8b17072a0b9459182e30bd62c82116ccf3007636a405d8253060e372c1778219045e1f2c00587d704590bbe679803b1b5202ec12982190f961f5c08182ef15b60c343218e2485df02ec01d82ef04ae32ea172c7cf0fd61f4c3c682e50726026a56dc0bb05ee002c1188e1c851b36a405d8d4f04a60ebc1d883b305160a8c04b82e700ea372c1b88b9d0636378c1868e250afe190c10d87cb0fba040c56d828c856302ec1588d9696071804a4d4afb868208948534a9da68a3d7c0d18f88841f083c03c87708f171e2c09b4a998afe33c45d14a918216125c3208474951f1614a314a77830e049a535ccc9043928960c182030a3607024f9c5071195219e03681688fbf219c42d453ba99205aa25bc3b30c221d3a0ffc1ff0156070a223cb650c71101e297872b03ae073429685310e6a326c3308407088e31e463b84e315f631f425b8b5129760cfc1a8928f186512de2988447080e14b42978c7909c631f457d8a91172212dc9d88c32896f14bc29684070a62111c63c84e31936115463e8afb13e627d43308735039a075c3958351244201b454793ff255d111e22384df0a75111e22384b7080e326c22a87df263627440c1864f0e761404345854f24ce26aa3efc447096e11549da84071936198439a8531039a075c3958b4115d2312c610945518a514ee2039564896f) (ReplayFast.packedGroup 6 0x84013801913b624fc48c850907260ad61a890648403009c1b7931b13c627ac2b085050a961b6c4f3893f2a22275c9c8829f1312180406182b5040230fa15ac1790dba14b41d3802b0042009c00c83d907ba1d640fb8393056a277c3ec899d24f2246215ac75902f21b7429683a70d26232c4368813103e203443f83bf056a0dfa36dc0eb13b5152e07589db263624fc2a589c28b771d5c1ec83dd2ac221fc2c8c6930d2a53dc4ef454b93d61d5c4f181790726152c0fb850500560084013801911de0b8c2dd8d788a970e4c1da86170a0a27ac0158021004e0064103854b012e1644980881d0f764b442ddc12f1231164694491e68a970e4c0fb802b0042009c00c8d470f6e205ca8c8351123108060138019250e17ac3df8201015e0aa2267c46b099d14a634a899c886f0f641ed83dd2042409c21b901a8a3b3c8c79884091ea111b61308e2081d727ac075958a879b104426843539f3618ca0a8c3d907b6560a075d5790a5203ac28e83d707ba053c3438151129e07cc1e687a70a461324094835302d50f36075851d0a5205444a781f3029e14bc3fd8859079a513c4fa895b13160eac3c0817302ea26cca2592bd13420bb41a58df686a70d4c1a888f512f110ee44f8ba2879b03ac0a880b10a3a0f641ed944f13ea5434229415181d61a1c0a785290d2614bc1ec83db02a20f3446e89c3074a1d641a892f902de38943d387ab0ff61d84291950d0e3e1b44372887d08da1e04058843b08a626c41c9894288db05dc47c43cd82a203ac47e890d029e1a4c29786f309160f341d2875903f605bc9108e25244e1e9c3d585710b222164a09846d174622142d384090b76152ca6a88d68b770f5c1ed86db10fa16ec78e415192361e9c3d788b510b2507c34989c30eb20d440a8491b81d61a1c0a7852907ae0f7448e88dd123630fc291928f09920cfc9c3491b8d0e0f5c1ee8351123524760758687029e0f5c1ee88fd121a246e6ba81290a461322486c0eb250e30fa47ec33f06a20f1c61f48f982e605e449a92bd28960bb4953893091eb468461f451d8a3a251a294c0eb0a520f5c1ee8687299123760f981f911b923ce1ec83dd0d2626a2478c28b05da0dea467c2e121f11076111925281d7561c4f7947901d6137c49f8207083a0f5c1ee9151028a149426489b527721984abf89e7121a27ac4ef95610b4e1a4c46740ebab0e24fc47884df2b0e27bca3c841d07ae0f748a881450a4a23d448684c9136a23cc33080eb11f207e447748f99246169cab088ce91e3137c4f7958728f2107424583d707ba27fc493895511fa05140fc80eb099110763a98751142103ae8a8841d07b20f6c4dc81e701d617c422989f7123623c44f889f90b4e01b4aba922681d7454447a89b5121a107433080eb123a23cc46789210b4e23e2490c0b71242256c4e189f7123627c4171837c9243169c4c6491d91fa27e405b899081d7454447a89b902e626d44868921038a025c4798927140a23f4508814f00da11743c0879301d523ce2b285530ac2156c1ed8693123a23cc50194ab29ad26e610181c0936b0e944e1490d8a5e14b450048f58da21b6436b957f2972243447a8a09141626844c0c5a7244524868a8841d0042198410185530ab60f641ed87c9102a224c45581c102e6079c0c0924b1242256c22691f108a61154a9089b5187e49641ad833f06ca093c35c94d9130126d61da91e9077e0e544dc8b571369248648d814f13e110761eb83d907ba45cca5583ef083a24848d4806d11f23cbc47e51a987ae0f641ee892712463cbe2d394eb09d646a2490c3d907ba3cc42758f2e883b23d45048921083a282aa55c5650aa615841eb855b07b20f7448e8a0511e6280c500806d0b4e52aca7551738aca154c2b0855b07b645cc1f7891d140a23cc50194d780da169c79e517387ae0f641ed9172a8f351e447794d7127d51e60158021004e006448c951113ae562ca3c89eaab17137c4ef547980da07e4a3c9575867e0d44aba5587ab0e27baac4c35126e1561e26f802b0042009c00c89eb1232277c14889c2921b0f6c1ee890c93531a544d4558587b20f744ba87d912bd08a6300822885ef192c17b5583819a114aac0c755283155fe36c86d7136555f61f792a4aaf71d6c16c8628aaa302e405b955093ff27fc29289549b9700ec6e54d799af25312abcc02b0042009c00c8918aaef07dc0bb81aaaaeb4a3c61f407f808616042a0807ea73716049cd52038d420cda17bc11306e20bdc90192a29dab3b54446557383020e22ab8c9df07de275a23bc52f0a5a11da0bdc6af02f54dce105803b00f64dcaa07c20b0af616dca07923ea8fb1604a3e5569806a15eca44821caacb4de461f4c7d84c24bea3b4c3b7078b30fc3b483c492e325d41f78970866b0be419b83350e8631f2ab0c5f90bee55464c4895b13ad26464ad8990910f221c4b655458e861c724d4c9a90fb2281aa8ac6870e4554461ec83db0c0e117c225529f88c2544221cc43927cd3e1e28c8946987f00ac0108027003230fa22dc7570172116c2fb82e10b524a7a486c921264a24327b9cf7304e23e1aa7bc7d91339536676d89990e0a272a4e1d28d138522963ab85a91149251e1ed83dd19bd240e4818946a993051426454b185f20c428a8c51b22a152ae2758f4a92b7184c1ec83db01ae114a0efc1e503be))) (q (q (ReplayFast.packedGroup 6 0x238610a82a50546174c04b8cfe91bb1b8c38f48db842e0854ab948c7815654ba462c2151dad22f610a83cb2a6a0a8a45ccee306e23c0a1e5c215250e4e3459182a4831b06341e548ad842e0854964486592c625644bd896112560e4c72d430180320c023bbc3ef108a216421e873323491bbe34a814d0f561ff4457816b254e1ae4094940c8ab7134c02b45538d821b1c3a743dd81124cc21edc62d0c5e19321ecc69d0b410f5e54e92d68797085c10a86ef07210f16a9a952e840322e451f40f3833e03ca075ca95177249f4523402ba266493c9a240278eb61dda010c0211e1a10448a640218816102478b40198032009c010802b123222b41e589d7117a0f148a888ad01d60f2c27189c30ab621941da861708ae55c410086cb06d225940658552840303ac272820107ae0f641ed83dd227244dc89d91310a66336c89e48bd81d613944ed43c5805603ac2728019029222b41e584e31386156c43282df04020f5c1ec83dd078a252c4a1892d07de0da47fd913b092a44c21e2c9c30402530c09788ad079603ac27188bd1f0e23ac29983c4917b22b41e580eb09c6270c2ad886505be08041ec89fd140e260c1f783691ff522b64e1855b01d6219417182df0db62382443cd5f29fd21961eb83d917d11da60fd92f11ae91c2e20891308e0f1d94970455b81d6156c36dc3690511156e36d87070042156c1268ed08e0f1c1c36d897d12be1c2c470820101d624140fc84e32a2225d44b892248e170f641eb84651b311c1e38380210db6156c12683d707b21c2c969876912da01c4483822512111da685e8d95082242ea385c92300e225f236dc0eb06be1b6a383c70b0e0e2412385c07100da2382383c06f11b51b6e1448201280225b231bcf0708123c2a2c8c40b082e44fa267c699099d15962e982ac8ac33c947a5848d1ea10f161eb83d91b310806abc948b078a0cfc10088868aa703ac272820700560064a838101029214cc31b8bd2857f17e415f453b8eba289a1e2c33f01d60f1429d948b07ae0f644718be88a77522c19f80eb07b2256c4e183b506860d344e2958511c20fbc0368eef0ed23c3a294c821269e22fa21cc7450e3d10de20b90dc857f088c15f43cb87b60f6494f4201879603aa0a8c52d087103ae0158021004e006448c843707b20f742c887d90aa608044f580eb135e276c2b2899d0dca14a429683a90d2a05341a5893f03e604bc0bb816b27ce1e9c3fd832305da4b241c681e509ba1d240a889d701860a544c4443787b20f742c887d90aa627ac07584370a4e276c2b2899d11de237449f852d075205341a59551087304bc29d4437803210dc2a9820101d600ac1eb89af13b623bc294806d029210e48d5812f1d5910e601580190292240a21bc59107b20f743ec8553040227ac075802b0042009c00c89af13b615944ce8919075205341a584370a5224fc21c85090ac223d2294c6e50ec214a221cc5650a5a008400c802b004e246407589db07b20f6c1ee893f029205dc0f9812f204210e480d44378b22154c1ec83db07ba4c6c9a189d7127e03ac4ed802b0042009c00c8919029204bc21b456584020f6c1ee89af264a278a2a9c6db0aca154c075868b13d60f5c1ec870713de19946e947078db615942a980eb0d1608044f583d707b20f6c1ee89af13de4c9433289e30a0e14cca76463787b20f7431b84990926469a31bc3d907ba46b424691b08c631a541a286b88b771d0c38f4529a6fe149c9ed82a10e410b961a782e4845f098431b420193d614a43a886d90aca154c07582010d160e9c1ec83dd045e45444ed89e30cca14b4283870b0fb2277c349949913e6219440985330a6a22f42dd887f0e0e279c2f885d30c611c2e07589db0a5208bc4f5915113c6267434a85070a5a1d4436c83a72af20d2ca5788ab115a1f244489561294255944f3422f845e24fa346c531045108be0c885650aa603ac100868b13d600ac1eb801907ba08bc295852913c6276c0a4945e8a5308044f7422f840208bc36c89ee845f08044f583d907b60f74294822f0d1a1d0c3a4850309f6079c282890d08a614cc4ab88c7040227ac07589ef13b6275c4f387510cca14c4ab094b48a530f6c1ee873b0a6a13ea117c201074e27ac07583d907b60f7446293bf0a0614143a2890d040e054411789ef13b6275c3a886650a6247dc385828b11224bec4c4860111f222043ec8528918f025c0a883a716c218dc2e9928d187e1d640fb8d47118e1eec47989fd132614c4300887e921b05d4075820113d600ac0108027003227bc4ed88ef0ea20e5c33281f5275a246247cc20113d603ac4f789db13be1d44332852f29bd23161ec83dd03ca13742c8c0eb09cd08be1c983c9187d08067c383a713d6278c29686dd0402164446288f9045d23f634994b3119523e607589db0a1223d647789db032200ac0108027003224640a4812f2a81231622a802b0042009c00c83d907ba11944f387572ac216ec2d388611096505c4ef87d9133a246434a88c527e908be2c88435045e080246bc757130120360a6834b275e397a117c0eb13b624fc293822f08cd1646100845513c61b7429683a713d60f641ee856113ae256ca88898913ce23bc2fc82db0eae169c2c8920e8ac311844eb454b84121efa100c9e3263608049da854b187d0ad63ac82b48a9727ac3ac80eb0056) (ReplayFast.packedGroup 6 0x246e00c93fc923300646a9490f803237a2486c0191ce5242e00c941a92130064736490780324aa2482c0192679240e00c8b64920300648cd472580321c9247fc01924ed209600c882491f7006493748f9803249aa47bc019242123d600c920082af00640ab402d803200b22b5c0190ad510b62d39424819f177c67b842d019d02564ab809491e71bfc2ed48ef842e084c1af920291db38741b648eb83d21d3a114c1fd04511afe17186be91cf0b8ca6040258eaa009203fc48d00fd238e2fc957a91c31d5c6cb439d80860e7246fc1fd2a71236e05c92aa84af095c76948d986be526a465cd851905231e01d8878918b15f466448c18b022dca45ec5752a9911fe25d8b2c85df07f4a7f415582aa0bba0c3c18708fd22e62038d2c90cb101c6d94851880e384a401c407198d1fd62038e548fdb101c72947e1880e3752384c4071ab9191e2038cfc8c4f101c72c45bf880e38fa2b3c4071c9d158e2038e2a8abb0064157801725b1106e300841a88c707cc52e44498eb245d215cc7512365095e13690b4844f0d2c72f417d82fa54c202dc343246d00a612b844900b600a49758227002e0ae416b82db13910ae647b8016844f085415285d3054623b411381f903fa243a113c213044e42a410a90d3012e0ae44f2875b137d0ae600b82b70572089c02d802908c627249ee8e5688c7016c01493dd2489089e1138449918e016a1e5c45f2635089e01488c5044d08a616b83c0844f016c01492eb044e118c4658962844f016c0148017055e084c11388e3079624944c793dd11f6283c0fc85f90452273c53e4227842e085401492c9002e0abc2318201119625ec4b082270b5225a21e5c029042e19fc1e2c3690621089e10b821521c60dc486b405b844e0f1445e89370426016c4e5892a878b089c1e28449079624da224c217042a00a496482271266095c4a8805b125624042d580711171016e00b822704ae254416c85f9042a016ca9782a5067e0da42e989530ac6169c3114227878a11244658257079600a43b08217042a4b2400b82af2a5e0a9404b85d308c625849d9896312f621940ba875b08aa089c2828bce88c7084c141444991960f2c0148217042a4b24109828312c20e4c4b143bb8ec24dd212bc8c5005108a640d8897103a1e6400b82150c4e4a84702418d806a095a014c3bb0052016c19f8215054a54bc46f80170756085c1ae83690892159c3aa83990ac61574401890112a624bc0c6838b0712053434a8d15129a1b440b9852d0452118c4a0455daa5e085415285670732158c1ca8755002e236c055890b132a26dc2ae88e68acf005c4d38929142607ec0a687590d2a159c05588ff0abb0b5c2ae83c08acf237c00b83ab042e0854401818d07160e2468a8a0d0da205cc296822913f6118ea9a84631645112622489a71252284c0fd87592a32157637788188893085415285d32a5e1d5422485631162206440b8567112215743844567842e085436886d90716242c4ca86ef136d1576a9784490aba158e0fe81fb11b202ac480455d842e198418a84490ac624bc4d186650ab9158e45888190f56085c33083150252158c8c389248ac722c440c87ab042e198418a81290cca15748c389008abb05144ec44498eaa085415285d32a5e025c10b81f726e2207440b87bb112211243848661062a04a40d3817302ea0e244d64449842e085436886d9071626b2014c3bb12d200a400b82d10aba084c224455d93da0e544d643bb91be26fa014c9ed042e08541c4818111d60dbc46f801704260eec3f688c1044a23bc49b82d12a5e00a457d9041213e429495185bf0102191c3f087dd1fba1fd43e5830d10a242c2014c019002e0b440c682250ace15542b182130aba23cc6a5818d06de159c10b8029042608548629047214642cc38287010af616e486190c711c2540c86048f39a2a42b2428c85110f123be46f83bb073226fa470c64b28b60d62460c997073224ba3f6c963073224aa1ddc8df002e1fb41dd822511811fb610b8215071206041c586d111d6063400b8997133e257449782d103ee142c3f643bb91be0eec460c217042a0e240c0818d12c625dc495875503ee23823f6cc7925424d7a1ddc8df06de063410b82150712060410990a102e6005c3f68937129a0b443aa83410776206440e88150ffa204c936940524a6252447788c1261923be28384df12891fb610a821707161b4446f80170fda23bc4df82d103ee4d7a477c18d0a1627823f6c2150fd923ae10b8213042a0e2c1c48743288d237e475821706220c3c46f84bf2ac523ae1b288e3919625a245cc217042a22e246fd50b042e0d9c18783110d0635da465c2131da1221e2fb85ab10db07ec1a680268d7f07f43ad88868a07387427341f59ee63a0473f40b183d60b3a012c3952989005e4c38213042a1afca1993bb23f60b1c00b80250a4e2c8c8b1402583c21cfc9e64017930e084c0128c39130e1afca198213277608548fd82c703c21cfc00b93cc803f1f7c4654017930e1afca198213277608548fd82c701621d249e988df03ce1d142828217042a0e44014801f004a005c4ea893b135a23b44f2899b0a6205d40fa850313ba138c4f488d71231140e10b8215072226b41d389d90ace00a42658153256e1e44281886d1196278246fc5f10426137c768828312e625bc46f94ad12b9)) (q (ReplayFast.packedGroup 6 0x282c8c5897a9bef45b42089152823f047ca01492b9256541a0c3d2cd030d1a8e351874e9a93088c05d939f23c92c8e591833c84bb068c69a425384ae414475e825d2085029e6d182531a91028605080a700592aa60c18aa89bd307dc1e04dd78e8a1c826eac13d1ba7050c0164aa983d223ac0c08aa89ba3053c0b787770f4d36ce24f84972291266e25e84bb209525a601d89688c0b4e0c91f46038c0618144cd4d9b844609246cbc0bb258536566ef8e9f282a0ffa6c7c3d3281d03ee10380fa8a0307a42804d89a0da3c54138916c95f705fc5c946c38d862bea1c2c38502420c126c3c3b111ea00b40f881210679061e0168cd3030d27b64f681f09b0b008c6694d79862a4fbc1824cf787fe33dc34f8afa844b08949294d778eb22e92133c267280130ce1a88c329abf3bdc20891069abb00d46c44d5b9e12356c20c84152269356e78284131e15354e47a836c9a9715342ac868a92631d9449894210c661b3c30186749a5b161c9024cff8036091a67ec38313cd136e4a784db03e133de4d990d929e9336e20b8efa999343bc775841721d5331e82990ef04e23baa65bc15d0d564f82558c0bf156132861168caf082e36f2641c06702fd31e632d8310845f1d7c1174c3f95be30aca0f8c24983b15ec75a4bd59c5a16944d28ade8b4b16946c74bd3829a50fc9fc4bb9a32a4c4c8084b73a7a24872060c49f018128163268a0494771d5c35e45818afa160451d909c8277059409d4b65858609fa5b0c6ab12351a9e1d7874f24b61a9a59ac14100592c8e17d890a95f7170433a4aaba8ca1322554c5c10de12a7e3af863293db006c4f64a9d8caa4ada54ac1e303de03e2532d1e5048d297651f94e7031d296625a852a947f03dc07a81f0944f27d43a74a1386be19d43674a0d941a3a2c20b8a649423138c4a78400941f1a841af853a941b3e8c7d384111d11282e4bd849f157d170e2e186a78dd215aa351c6a30d4e15aa504c417082245dc8bf848f22f1281e5458a2114e2016c53049e98a7214cc26f89e8940b19542644a038ce624fa500c495093e3efa4ffc655023e4ada4fecf631ee2124c7b445a58b4a0d2c5f249fb863a100a4fcc9f9202e3abc205901c93f327e420b84091d4927e67518411201d27de248918e93eb1aa4352856a93e717343a749f18ece14f24f7c675062527b6011815e93d7484c18949e983e2139c5c9815f023e13224f3c6c50d9a1d3a4d6cf9f135a3e624f2c1e303de04022b4c10103de15a206cc08b01b1278e65b84171c0527860ab8dde93bf465c8be8f2708123cd221bcec313be10dc76f49df8812102c77149978d361b3a010c021132e450a4eece851f2d276e2d088f893af3aec75b49d593721d0c29d49c98122334a494c029037b079c0f0892903792486014875f124218ca4e2c2230176195c19989c38b8215aa4dcc67f136f1d7438e49b583ce07840e049b38e861cec36741b9837206cc0f849b18c9a195c18a49af95162a0c3328a8c932f455420b8f0e8bcf179c3af83db0e1e265a4d6c4171d0d26a613582691e2d23fe34d88fe934f1c5432649a38066341226dc4db0801268683784171d7d267e1ae8d72933b0c9c6b9499b8cea24fa4cbd2c30ad5265637f870521e5264e4c98f810ade3dfa4c9c5750af63f1a17fc3af05fe539c0164991834200e601c87d2931f02440f8498d8dce13ea01cc0390f461e3474d45018e8e1402238c57f1c6110a6417884d08520034238498b8076325a4c4c5b726b9261e27b88ea91871c142ed48018dce14023c5c5770dfe3b54479465d870e0a7a2fec0390f16325a093c127121517ee0c2802c8b4b0d0c1a88bf686e7214c07e42118bf20b6c5ab410f8d261d649ad88c326760d140a985fd0bf6218c42c8801103e22ac191951927e61af4321810f06e616941084111822219724c1c4570eee51624bbc97704d209ac7ac49818e9e253c7d248c38a620ea4461497d8b025022257c4af091112b6256949692f725ec4be90350932404a4bec48d091e40624bdcb35207525e604781f092ef418c89282711df9246e1ae891a885f10c421785cd09fd25d6161950884cf0cfc6cd8267208925ce3a8949e92e307dc1c9939325a125be4a7840292db49449204969a8ba2b2a4b2c4b519dd0dde417884d06ed258e134956892c300eca22495f84361f443e78885111619bc2a4927e92bb15cc02083e0818348cc02080c092b7121c32886df0e3d25661d787610dca0c724abc3e507c6004492442bd8172180416b82bc8d0314645e740bf817e2aa41ca8aaa8ceb1a0433a856a92ab0444182444b8896138c2024953825e05b24a8c5f9004d253e0318dd6929b1d8ca80494b9a2a10cc2e687209293035401647f392660a743f9856a87230e440f882c125c9251e05680a502ad25169ea92bc87a315fc13783d11941250e085847492831b8c38e493f8e921cfc36749378416361a267c1f900da4b2c5ab431d8b2e53ca118c7d704621dc4157831c803f007c26740198032307249ac019280d19ce00c8672926700645ea493180325252497c019278124b600c8a588dcf006437342b180320ac20c5c0190315111e00c844682ff00640bf492b80324ffa34dc0190d3524a600c8a9e924f00649a3492580324cfa491c0191ab5248600c90148f3f00643cf479d80321e7248ec0191ba1) (q (ReplayFast.packedGroup 6 0x123c8cc4f5fa12e54dc83a4f4fa3b6464424991d09e533d3c790848f1e513cde62f8c23072a303a4add2d512b535ee2d48624849335ec1244ebf8022555a532c30702221eca124c24914ca0e1464b4c3b893212348484a938cee1c3c18e89328e971d0c3a4874b0d4504460889464943f41b47e681a11ee917362e692669223244496790310926405a301c0290c05280679b91b522fe10448cc4931805224c24fec9fd1402287c7d449dd9f124cc24bcc94f03e225bc068802c8caf253c0f8808b00590ac6045897884a700a43b582530562178c14385e90cae265c34d89dd08be18b4947825b0762377c32682d293bb00a432b86038ed6180c31c4657856217a414385e304a61dac01489dd08be18b49478347076227d419b8ddf0cad277615885e9050e094c3b58029251e3d7c22394a5068d1c2e12d8ddf17d11be61ff84010aae1be2158c287056118de2718400856300a44989421251e094c3b58029068e30ec19b82fd0561094e38581870c6e17ac1438d5b0b22277422f8ddf251e094c9828b6716ee2e345228abb045e038c0a6875523f60a5475f92f48c6f1c2c0c3828705424a3c8fd86368edb28e4549850b152d1c2e1438d5b0a721db43b592e1030e18de11793048b231c2c2c8863698770d1c88484e697fb2ff41a18c3a97cf0d2c1a88be694872e2c5bb8abb06fa2e12520ca4d14860e545204f63875a096a550d0f321e21bfc876415b82b62a82784c187045d31e663c8f089e0b3e4420b8e82967b024c59e4aa181aa2a82517ca43145e0e64526470ba26a1c2c7824f59811a10ca79ad56d25813cc611492fd1c091a9e2d086a688f711ec8fe42b1a7d60ac255cc5232a292adea7380ae95672adc55c4a179566285a797cb4318460e4c6074f278af6522491f4f178caa1202788c60902cd3c3e14e838e9e130c44a30831695672ae416b8ab29e0f04f43924b3f8c12243a56ec01108091e2e247878a95634e0c10e40bf817e2ac4573839315b923a64748b3e9e073a0c0078ef49bbf436c6ef411f823e07c2777c9f50675377e88483ff1bbe166c19d42cf8c26035c167494da5b62532772c74f063a1ab2771c01b031e479276fc9f5066d3b5638b874e8ce30474182445b80d607e422d466ba426529a2a1c6710a8619aa761c1fb14f92cd60a38b34987b01c47744c0b91622ccc76a85a9167f2cfc60583971891306e99b8ec2983331346298ae906fa3082603cc19185a0e4c5a646c998361b2461e8397180d3af675e84049daf4b6c38f4ed591622ccc2d488e89da73054614839518e13b0e2c189070d16179475b47c78cca1f1a60dc6c907320e4c60d4ebf872a2dba58ec5f90bee2c7259fc8e9167d2b1e17e8ac69d7b4a5c18e4eb78e2a1c3c5134eb59966482a752d42b062d3a6e3b392430a793a2e92193b49d0f04740164e858e961d043674c459232114a5bdcc4516f53a067f4848d1fdd36a66fd855f1b51047e4c3811e9cff3c445c485a7171539ce2e484329caf1d7436749f3a98e19322e4c5c913e512de2788482858b12dc92a82c496db17b44cb4b5996da0b645ac4e2b8d46139a622c5ad1c5631125bdce2b16f537c63ae899698734a0c1b64bb98eba1c7a513c3b1144d2cf661c8b3c964304cc72b8218961317944fa89f685ab2c8416a82df1611282e5dc9185091e46224fbc261282125ee6f8874e8f67282c95d897b0f6612744fb4e599cb2308a1c0c3811cdb520c1824d978532365a72dcb6f16ee0e545c64e5985be316a3f8c7f1228d395e01d803f1ec52cf6659956d199d2c865908b3c9cab1d243a2865f12312ade55b8395158126a65ae8b7717122aec4d48b6696e32dc45bc8395172d394e299883296232de45cb83991621393e36086c70b8254925a9c5c72a492cee1309520966301ec4b446c996622d4c1ca8b3a8d871b243614e3f920e0b32718c6e528e938b660492fb04c217ba0b3c167121938ae2d585a716f92c8658482d11641389626f94d317052c6663184df18b50b5658482d51631384e3a193e09b2f090c2b54d71969231c41cc8c289a9f54942e382a2995b157c6564b258b522a2a4f0d2b916c616a45714899864e195e32b82d2908322644208d70812b031c04a40198052006249ac029126926a60fd89a884231174108492fa8a22782496c57b164918c63ac86308ca7194c4aa4301915a0c02216c7570859243ea19892e9213153c49649018eb6243a44dc45711351e76355879c8d0300a4484425580522402053c255014d196e3b08680870b196c1c24d1789e212ac2a78433004615442434c978446365a0a8c1f302a12dd63aa956a962b07cca5d4b0d87a64dca346c3ab0d1929261d48d4e935317e468b452985ae14a2079c03f01e5243e2d593ca88cb0b8452442d38bd200a449289030b410aae6158c2d0cca308a117c2d326d1061e232822f28521194103876b27ae18d4733874d0c0e17a41558101297e02ac05480c90052241422381870a560c0c487425ba1a2495c12d47f793523afc13b906e8baf1fdc2eb4b0b8bbe0a9a493c24324391e3ea5b89268683325c3c7924084b72b7c1a08ace84ab02ec12a825b1a85029e05380ba91632c2c458422f8bd608ba585cee507320e4c5ba48b1962a2c2c5864185830a24123e3c7550f8e22c2555caab062937de6fb8f14957f023c14f4a0b957e) (ReplayFast.packedGroup 6 0x51f21f9cf2b1e7a102478e43b99c3a36520abc4df07e503ae94680eb02ae2f246cc8201036f261414141578cbe4a340758157040233240db86cb09ca138c36283b9251a080429990a50a6e14e45f48e9f19923b4465684670d72110c361caa903811ae665f8cad08ce49ec95f844527da2acc5b88a4100da3ca21dcc533214a2fa474f8ed11eea2c420dbc65f251a03ac0ab820117d23a7c6648029036e137c1dc41b786da14cc0db84e70a0620cc65b8ed116e1197e94680eb02ae115432f835f04022fa474f85d31da226a232fc0eb251a055c1008be90bca4bcc23385ed0a6614dc74f802906da3adc7cc83f707733b44521415781d6055a126c5e50bda0ec44fa8eb713b5055e946833f06ba0a0c1b48223130a00845f48a4f14b628a40a6869527564fe43ff87fb0a6621843d788ab1cbe2edc53d88cd0d720ee46ba816f0822105ca0f8ffb14ae127426f8a5481d7055c6cc80eb02e34ad476740eb80524a340ab8bc91b3235bc0b8817d09be03ac12684e306da134c1508297052a33cc32f90db1f4e387418489108cbf26ac9dd920b07f2330a126cd9902fa138c1b684d909a6137c2f68c1b12220c1c281859f0cbd05c60be84d909be138c1d9928d067e0d741418223046e436c95a920b0c260a8414b829511fe05c44a4900e82e32ccc36480bf02e223a49d5812f164e0b8c518417da9d2034c06b840082af0934101817d0cca0ecc0148cbf195a119c95a93bb01ae0a8414a9255003224d48448baf00ca015c18a8157201d19964d0835f130d05f6101835d050608dc11c90a9005232b423392b501ae0a8449a817c849b19941b4835f130e0ecc0148cbf195a119c36192b5052a139412649878ece19fc23390650a6647e438f86e3208d199633289a107664a340148cbf195a119c95a93bb0c26035c14b829524aa006449a8be3175e0c5429c85330a6e484c0f8836d09ce063c35589870e9e13e45e68c0b0d91268694680290bda17943b0846720ca4ad4309836d1b2e1b7c5134665a51a0cfc1ae8283044608dc11c90a90cca2fa4664805721b65334222855b0a66137c99490a50d92410c0b8466584460ecc9468029195a119c95a861301ae0a8414a89350a7214cc29b8a971ba60c542738129099605c401089ad1dc232ac2ad89a11e52038c5034171966623a436480bf0eae169c9d58b2b146619940368170a15308e41d980290bda17943b08b5911f23e6423385190fde184c3515011a02240ac20b8ea8a14b510c88e4ecf84aa436c2a69310831b04240c64e89875e232c4584e3fa4260c52707c761076638fca0881e10a7906f607480e71d11055e14b81bd0286055c0d84c999c1e333a4bbc9772136326476750a3a0e20a0a837c23700592aae8378ff087e72aac98383f2a143095474f509f8bbe0a8a844c0d7273a411a126d09f1d7e358412693312111427e18a830500460074566824d21134eeca3a4afb82862bea83ad10f1f66038c7a149dba822276a839c5330f653b0613b826b1d8141be75680e31ed53f1e10380f901923f1a789c207044602ec75d8f12a0cf070c9588abe981722c46058f691f21403e15082c3201d374e14a8297166a2aaa4bdd0fb2206123c87e49498a6a25ea0bec2a3129205f414b8dd286030c049b75065a77611b42335047a56a32cc8f15045a85e410e248948ca03b1d842998e2b1f32015c1fb90da9c570a8c3b085330a721c7c21c86e528ea333c045845301f2119a47fc761076600a42f285ed05060a8c11b8239052e23fc16188f91266406c7154e99806e010474c4be3975e4072595cbe317da0e4c59548ff842a08e416188fea0833fec8c8501d862a450459a501b966a26c2807d00f0389405e82a90ff04e23bb280ac1b11d7d404e0f3808b289651d2807c13d02862432743c223017608541608237052e3a1a783d21312093b8e0528cdf815a00b25d5c0ab0152088c05d8029060e0d5c90992c9120a529c77184b919bd2d6638787150cf216624cfc22301763c1a4c2c99f1d3d0b4616a839316b226141688baa96b30b7c5ac4ffba2f210447914801a57e12242ac88009fbb4794196949c99e72ccc4588cf305c228ca12ad2b521b60954a4982c68cbf24cc47c865e9f8f32fc1254f13997e41c2786d08920b244441388ef28abb15741654f01a0ba44741388ef6979b3b8473f8f00963b17dc2fc8c05163a0e645e64f019e0245a2647ce9f048e455c02e845293433c4c4d08f0120ce453c8948c8f1e1935e62fc887e929305f46bc40d181a225226c2c45101a230da21cc73f087126866c689a0952f047465d43f387e60c522d0c73f0b4116ee39e85ba836f0c242738e1d036e306c74f4a7589024adc6c2943a8b33325c49941b78b0638743ec865128de24cc2f285991d6d06c60db81b103e118563899411063a185251cca75152e0e6451c4b09876217b45844fa98afe51dc91f4911a172244420c84171415140e183850306d93e9e18388ec9f4744b41ac91809f3300a42f688f90e3d276e01485ed0e3e1d144ed4f73833e3f027afc8c10afe15d48cc4c3b9ebe30ec7b94f9784e23ca27c8d29b1ebe09c47a74f87941a1c9c4b08a009eff195495f4f01a2b644ac8a6807f20dd3b8678a914b082e45b217bcf491e023c5477082f71e753da6a658f689eeb2c3c2868b8c9ee741cc83d4f69a31a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57e5668d3d02be2ada58ec29d05492c2601488f51fba0cf2563cec128912ace11a93ba9503494c45f8a80885f10bc27e4a9b8932123488d40e59dda03947c549c393621ab44e14a939f823a4c1388f7c951f34947348a9a94f7325c1274a7595be2bc41718a208b431cf42d04a6fa4ce427a2fdc389031217ea4f6cc971249261e9b0836c81170a7c55f808b13d9039e83a80e7130d297688a84932241036616080d894b73da47a74a578216124469a49c59c9e51aa477c5e50e322db22f3c8ef138917862f085e692971c044a54a5584262d621c0c08f070124be0c38b3a8a3f1d8478f405d80ba24ba23dc51f08f5293e3768f0e93d313944f44a43a8a233da118c20d0461260e2fb89828ddf0d2c3774a1381ee29721c8c3af072127163508a128bcf084c2f342ff842e0bfa4afc2171389252e2bb895e899f117426748ad8112252a3f9c8ad0fe529060fd8b74900320042a892be81630bf44fa833b120e02c251ec17f038503a68bd81eb27c9039e07480e71d2528c661d8f911f2e3da250aceb5059d23763b0851911b9284611a9108941347b48fa8c830385281e2498ba28e4b088c05d87248e971cf43a549e5a10e47347d98dcb2389059e17d82fd0bda241c0b349db9e524a6a3cfc9f50f3d26b614b906e93432a2c1718c6e8f5b1eb45198a6f072628f2484c0150092285232cc517262d170e5468a370a162a1a226c44f089a183c202418d81d616140c643d3951a30b41718c70831b13941f14081907a03aa00cc56906be23a401480eb0b0a006436686c5240a005432c8a8f2a4217bc65f8cad0b86171c2e08305017636446578daf1a32350c6d083d30102063232cc35f01d6161418a92db08731f8c5dc40198ad20d7c1b488e9005203ac2c28201076600643ae8301240a005418a8cbb107a10e200cc5ef197e32b44848659003126368fc91e3191d15a607585850ad219962f785c710a60a8a2b4c56906da23a401480eb0b0a17944fa8853240a51ec8258ac7002624cca3a86110cca383a389c90705f6243a2b4c283131a0d740758585240a004c008885311d200a4a78824f0aae32fc38987610ad11c4e11180bb0e261c64a088c9713621a8c356498d850608dc11c80eb10a6263401480eb0b0a0ecc15185c7052e0b0c2f7856b0ec2406a4c6d31d01d5261e77b80e51f1d25be88a8ff1092e44824a4c50918d924d61718b368317263427e8245031520062448183100124be1608246922308dc48648ff9de64414208911091d30fac07548c188725482419cf5f118241ec2b89076823f135c26a811e8fff31745758c2317762fc22e1c3af0b86279a179c2f306091fc659e82a28f671a5430ac14d2441086ea3b821a8ad338c438f42d58cf22462162c57519ad06de07f84612522196c68a41218e2a2a4a075c1b701d62fa45e481210d9a3284103846109c618dc1ff94f500360074064894f197e25643719507031d09367828f8a824306dc5e48be901d6118429990db058a0a8405580a301520a0c768817119924a34497836d049a0ee4458830908720482162c1b717d22f240758461040e2a5475d8a7901f225bc0638cbf12b251d212ac761179d06de0db80eb1b32095465f82070ad1095607581b701fa0a846cc81710bca2794a5f939f040e1d842b48d7f179e166c30a424196c60e4c16c8ba6836f03ac0db8205036e03ac12a82a1015602a407b80f505aa32fc65684611c720da427183ff00421c9c5c8846107fe10dc3b382af25f63c6c49a87490e8a139429982c514ea3e1450089f90f66090216ac0eb04aa0a840db82d517224bec365942685ab0da40db42558546171c01481b701d60da44958255040e118453c8d4f01f232fc65682d50192031ca72829f004228340cf81a513f20c1c59a956d0fe24b1429586219e9e282494d425581d606dc75d8a950cfe081c2308a79142238aa0dbd28d036d090669f8b1104d20fca0ffc1711ae506de0ff8241036e2e42126c2f91c260e2a0dbc24d03fe03ac12080a90506088c12880ab054211542e9833f036e0d74010843708c214cc71c825506de1884184920d2a491886393802114023d7c10d87cb0fa21f74442881125460fcc01a82d10e06559c1cf81a313f20c1c1ab8fa3233a10248dc42d1a30646f4204919e84ab02fc4748b33163a4eac31094eb0e062caa126c1ff048200a407591a3049a24ac16a8255004228340cf89f90a723f1c07c950f0a06031c59a424d83fe090412642558a72118407c8cbf29c90936075828306ba3c4a120c02901d60ecc0658c0904aa0db412682a101ee3c6ca9282411e0e412a12ac02901d60ecc0658c09049a0a8405180a901ee0a0c97d9525046e248c71f8904849b29e407541ff906600a412a85e50bda03ac1b6826116123adc3ff81ff054203dc07a853708c2093471c8bab209507fe0108ebb141a07fca2582d505a206945bd91ae90671ffc06f8833005203ac141835d16b2088c15180bb01ee03d429b853308c21c7c71c86e517562a5c18a48338ffe0a0c150802916b240723ffc5ed01d61ae635c8e2c84ab03ac12a87ff106603ac2f292f31d3e048601485e50bda0db41d8934b13ea0a8c05580a3015203dc07a8d5303e20cf4090818f0dc61d84513483384aa06da3ffc1b705420db4809936c84ab17b407582550d730a8453c465f8932) (ReplayFast.packedGroup 6 0xe140f8928d0a6614e40a081c1049204445328df3085e2e0c5f48c2305ba28e43b68df683e3263495a8d15048e00744aa418980ba214c04182a1012e3b44075862d059218bc01485e30bd217ac18a84550a7214cc22f928d03120d7ca3d832b144e226414d84e709a641cc5c14189867e05045328b79172e2d7c52387551e610506272836c81b3438c7738271209d0176041814100ba012c1ae81890c5e18b406c80290a7207c2179ca0113f2127c24e904083e3178c18a82a303e23a1c00e82f329c1017604181890c5a0d9c06c853906be0c54151805d05f90d9e06c8083251a3b62194d04719fe10ca179c2a3062a26c41c182f281b3020c0a0928d03120a0c014853301b21b14768862d0c5e117c27284e3170641cc32a8a9d05a6007431b40d98bd2178c141836d13ea18bc3168a27009651ec19484e70a7238740ae82a301b20bec44c8abf0cad0ca6316862f0a72117c14dc5e30bd6132450284df05a61bc420084f7129d050604181892a5a0054316862f005207c40a0400f9e92003c749421b80da23920f8c9b103e227b20e5c1cb157507c615183151362412c1c183048283020c0c48283251a05020e5c06d14890506a96801500224c74316862f05460c544d881cb06be05020e5c36d19fa0c120c4c029003203ac5e5835b06ce1dbca96931d0fc6230418a801509be253465f89c2828318b4317928d08be0db41958cc31131036618a904b05f62cfa041c0d910a603ac31685eb008a0a8422a928d08be020c09e899f0aba0a0c768814106be138c5d54141828a140a041d28d0a72011418380af1a7a2adc8538083031202144f484db06ba0cb4768814081b347cc07585eb0c5e18b42f185e9054647cc29c928d0a66117c06c86af06d20d7c4f384e509c63dfc0e58ed11462436c0f889ab25621bc431e8f8683e33afc12382950651072e27186af1066072c4d592b120ce1bc40be863d00421c9c500821b16e21c0c31041cb9d7e18dc0108b111eea188206cd28d054600a40e582511da20db44fa829b01b1072e94682a30052072c1b689f503e20a6e09e81431e22419a0f8c36d05460c1c01480d916e60ee435381419162008206cc32d053605040a38f11011e479406c81f08537436c75f84e701b2047c3ec41cb854600a41ae8283039604f40a189ad20cd072e14190db05464a340e58ebf09ce036408f829b0653008405f87ad0d9201b44ed429b85460a545068be9140226bc15580e305ae276c5e041cb85060a8c4198029091605040a384df135a022c14d802d047e15ac31e8021141a1c9c500866904321f4c3e8882b110a19bc38181cb20810bf63668cfd152d018603080ab13ad0186156832905fa03d407b859506b60f240518029062a1624152811d00c224141c08e6d129e2c7463285a08b2b028c054832905fa00a40a48d53147e02a401480a31aa60db407b8315054a51ec19585950a6e023a17ec149251a0db415680a900520c542c4904b05fa1c4a194c329055a052490a82a50a9e382ca3d8c390ede0db2194c3150292032c4e68a1d251a0a94156836d015203dc9aa904b05f60ca41958c991c42284c42387450cb205f2474ce9f077122d60c38b908e3b440c77e84172249147e66d910086e7081c7d6424f8a461c8a0a4c149049e061c4744149855a05241b98149049e0a949cf82830156028c183835d0052081c38e92751a92155c59a890b1c1655b495e852a8293093c28f81488f5f3304615416b976a4fd445a87af02d635d40f98b36829302ac02280a301ea03dc9098149091609441418baf23e6008450089df12961c9a5d0c4c90d91242e9cf80a90052081c93a8bcf0202382c39d93fb12152c5e10380cd08c204024abcc2318b60b645e042ff962e4812127c95701fa255c18a824f05fe061c5cec85301d50bfe1ae82fe949f2e745d0471d840e49d464742ff840e1c7408e80cb05fe0a921b9c18706e603aa127c31512ae49d41ae8187050603f49cf8cc9054232b465f8bcb049e293c73c4cc9854a081c17fd4bf01fa0a0c9a68c8f1a920bfc2ab8e0a97971614075466581d616143324b2785b22f2a4abcb270a3f081c0c380eb10a654b498e8a630546004c2e3829f26661b9428f45ff92ae137c2ff471d8ec24b6c38e4b27855a03dc07a828304262c9c11b8905023a0c52593c283055a0d7407b80f5062a0186109811d054a2c9c03089049987137c20049958e0626548934cb7a23e1c0489047858f0a3fa2652c5930465323e9cf90a2990715ec98491ee98db0a6c1514c618dca30ee3b0871c958f0c7420248ef85be2cda412cac7202d1b1e87e91910c3a464a2e0c6c70d82170441289c50c1e1c3c2a944f9812213e4475471b8e3623ba5d5cbab16b919760618982811f023c47585cf0cb930765a48c1b85b22c6a605cc612471302638787151dc92f8e6528310979b1c443a745818b0241e24e9c9d324592ebe10980650059211ea87884697572e045b38b03170913e627c843289bb1d2c26e4ba799660a9a5bdc17d208d211e4238d868f0b3fcc20b8e9c8bbb15dc2ee923d246501ce01b83e10f0a01ca5bacbe90e4e36345634b6d80ae0a0a2d0c5a10ad52d6607582a6967b15bc84c8577213515be2ba85710ade427259dcc1d20c215bc82f4b2b8b4e326a527c02918ca4acc5278cbf0ad52c9e0f8811d0701)) (q (ReplayFast.packedGroup 6 0xd3c22e8628884316ac22e82ef05c61df45a0875d0cfe206c44b881d1026238c3128b1b0ba6482c9cb8941084214149908b4684f701c40fd875b0b5609ec16b4595851a301c4ea828d180e19fc1aac0290bda17946f8434f8d5e1ccc3ad86170b2a2b8c4f0834f0d7a0d5417745958bf22c6c2fb8b41277608d4594834505de206445784488b1730ec2aec6e1263d0dd69dd8c2082a32ed40a6801f25721a545ea8b3718060e9c4de89c1051a301c3ab83750776309c55c8f2f173e199c3318f3302a21eac28486dd0a5a05d41d387b910d221f451a93210bee17cc2fa80770efd0dd600f92b9036e235c53841b7803e4ae41468c070bd62d8c3ab85ed166e300c0ba826115be07cc2ae80eb0b160d745da8adf040e06dc61083751762032c3c443758a62053434a868d01860dd4524458b851a301c2f5855d01d62b7c59b85ed003e2b8c4f083eb242a42da2aec28904ce2b8a00fc55d18060a3460393970a0a19fc1278f2f11ba309c50784e3003d15761468c070cfe00a42f585ed0bca1a6c0c68e568657053c0f98509065604bc981401f984a007c5da453b851a301c293c5eb12411486a39835d0622046401494a7055a468c2f685e50f3d140e1468c070dc6309c3578b370e221a1c79785090a062b8c4f0846114e201bc7a845038a0611845384503851a301c34286e116c6140c5da879d0241140e46b8ade851b0a34a8b8b36851b0e6414643f19b0a0fc227bd47b06d904ee136813a899f214c15244c989524afa259c033085f09c454c43fd8af625b41ce43f9805224aa1e5c9072a110e1e42b8a9e860b0b0415240a7805a08ec182408f8e7a5512026c5ff21b6094a002d31b014e013400285390ec2149ca5481c126fa023c15240a7814e01343b092e085ab15ec55840a7800a149c05381c483870f8c1f2854d15b905fe5758c5b18ba2a0c1968c2282b729c45d88c2b1852092456f40a7a636029c014804d000a14e43b085270286498ca5480ad03821c8445681e702fe114c1fd868511f1050e02683fc814f4c6c053846682431a1c1c340a78a4e0014963404da636149c002804d258e17ac233404d809a001498d85390ec2149c1e58029038a077c0e0885303ce07a42f681050bca02b40bf80a70286048433b8c44828700a42e0814305aa114a0a1c06508860fe4777864d1811029e2f688c102b50136002931b0a72149c2e28ad3038100160a1931b099e171456985390a4e001471c81c2800b050c98d84cf0b8a2b4c29c87610a4e00142ac81c31f32193c68a4005a636050c220843f086a00a426785c515a647cc0a285390ec2149c21785ed1266070c2c580971a2a022402282a123fe1b8c46e811b257e289c3518653005a132c05d822d014e0014026939b0f961dcc3eb83f50466379c18d8dce8867209c1f043fd8a4e1c8a1c2c97b153629720adcf9907f6114a0a1c4b30052148498d85390a4e52040a18145070a13248fa8a3d099e056c52a80650b7654f20adc5ed0bca17ac293931b0a72070c0f48029147a1d8421984e702b61d2c1fe84671f322b0c47b44cf855a132698d85390a4e52040a28143096610bc01480ab014a267c9aa802d04a6119c0ad84e6896710bc29383b9877214ea219c029141110be293830d0e4647cc08243c9952a05221dcc6c10b75045608a8a3e870f19fc27343858ec2149c25484b312b50e0e01d8c0d1c690e0601d80351d050d9e3a087470e3d012e0a1804a865b0b8c22e8226865705dc97742fd85c62cac17742f78446388216bc2df069a0f02169c45f243d0a6e3b3953b076211849498bcf2abe13cc02b83351d7903fe230820701fe3a6c6ad4249816e17e416d84ce848f50dc22b8245909255f211fc14f1d29089e0fc806d0eb20d4410dd51b2831086605c92090eee1e4a0ffc3ad07620d1a0f8c2d91446238a0c5c34303134394a3e905082bf1cfc6eb4157891a25f20a0c02f179203ac01783691f3653e2017c02f02ae214c0a04157805e0ebc1d981572a5a004ca3a4157805e05060a08ca107660eb41174141805e04469a980ba820b17ac075408b9dae0c52041c227278a4a9a02eca6114422eec545402f80ba020ca1580eb07b600a4492862d0c5e17ac1508583061a0c24946845f1c721b2c29c85330d16129c26f808b04a20d74141823916da325c2ce86c30916057c0178437004227e43938be904321f2c3e987dd10ea041494b87ad017e13a403682f703461442082c36f2ada4a8c1f982d10436170a045c48b1c7200a407589250bc617ac150814113ea289c94a88e905a60cb4122936329ce2aa4057802f16ea10dc010872717d222c45178219142e0dbc3e5806d0fba4a8c1f9408380ba160c186802908fe03ac02585eb0c5e0f6c31685e308be24941518a6f0d9614e4299868b0916137c041825106ba0a0c11f823916da022c636802d020a477c506802113f21c9c0cf922b1641020e2f585830d961a2c253928d005224942f18309028227d4041818b16e60ee41694083805227d45139297052a549c1c38b0880bb020c02e831502220d7442980eb0c5e18b44d880290bc617a42b58283192e0e1415081ff04720d942f5845f0a7214cc71c8157038229946118be9004228e416b8bd107322c7a088c05d0106214c075862f0c5a26c401485e30bd215ac2f583150542062482590a1192e) (ReplayFast.packedGroup 6 0x257c88442139caa114a0f6caa1132a32da0dbd21517d106a602b8be8828712e46b04089a3e608b40d480bb044607b41d781ef0e82078c1d680450052232c0db821306d2138c27289e3047606ec0a1813d0a7a2dc412084c91002157c0449267005a10fc0334241845a276c20b8a5a847747cc11681b70426278c1b481a9075a08ec744853306cd08ee10984e51ac207bc0f181012661084e1d681b7076204441b641b7812e47cc1738311035306a41868deb196a105c66e41a987623d8c1869385017506366c1829e82db068c24d804102724a741f0416b8ed64ba20b3c17d27c505560a48288814f047433880a70662539a0a8c213023a0cc44c7802c828f4e3c45d41198c823442047c34f011e0e4c00f8ade811f2b6400fc28d180e149c047833f02320d3c0f9801f06d24ae4290835d176a0e4c377881907820a346038b6304820cb49d58a69044611b208cc08f003e0d7429d815116c5007e1468c07011e04641b6801f0bd6063200fcae3069e023c08c836d003e0e4c1468c0700e219fc46e8c13136e2ae43688f2f0656138c608411995c60d3c08c839300e2023c1af92b90a420cfc1468c07028e061c2f58a6915720b744a98f2e828f0d3c08c8393011e0d7c95c81f3067e2b8c2d6852100e2489c6088b6305be05b426f812f1e5d0466047835f257214841d88ae3067e0d3c0f9828d180e300c29d817513c204640a3826100e2489c61286ab0ec20eec55c874f184e3cbc284812f1ea206a47578711012e358453c858a828f2b8c047835f257214ec5b18a71114a3094355845b184201ac08c89e107620a34603845d02b63d1430987610a661d3c281872282330a3460380eb036e0064343931c811f0a3460385952572023c2f58b63023205440db8a7100da169c0ad8f2d17363c2a08cc28d180e023c2f58b630b2a4ae4290834f00520e4c1a88155181e1a1c2d3823b15c6046418b83110252051c3b4816b02ce090211dc28d180e023c2f58b630b2a4ae42d38351047505562ca92b906a20a34603808f0bd62d8c0aa8ae313c208ee2ce84ee82ab0d3c097859525720d441c9828d180e023c2f58b6303e604643b482e3048229a42368223046a2f4c5da4119851a301c2f285ed0052052c0a6879f1769023e2ca92b90a420d3c0f9828d180e023c33086850d0e3cbc0978b9f17fe2ed408c815507260d44a2b8c110f3a1aac2ab86e102b211aa0aac08f069e165495c8661051a301c3438f2f0a422e7c5da811917fe19e434280290a762d8c0aa823d046a08ec47c856b176217e4210846b8d561d841dd874f1816182c201442198060d3c79792b90a420a346038c25084216ea0aac53b16c6300c047834f0b2a4ae4330828d180e1a1c7978521173e2ed408c8bff0cf21a148848155290a1284282846a8943057c9be85a088d74ae4612834f1e5e04bc1468c07094211ac2ddc3bb184d16868848c25067607940f58681176217e42108c270dc63b5431d4421874e142421045218eae14ec5b141198b2a2e6c571834f051a301c3438f2f025e4ae4342866103e600a41d8811907261d64172945716c630443af891d0d5648e40ae91090e9e232417d86e3123e19f426e41198b2a2e6c1a7828d180e1a1c797812f0cc24ae40f9853b16c627843ab9457184a48e41858ffc811f16541468c07011e215c290818702322b8c4f08b9b00e23c2a2cec59525720d3c1c982df04f60df41119109182113be2ca92b90eae0d3c0f98bb502a20b5c40c88af27e90466014831709de0c441568119054a3e247368905046e3882290c31713ba0ab2277c029062e056418882ad023224121aac5ed0bca265a1a7c355169616541a78a37155a0d545a58b3703f6061c5b1875b067e0d7c1b48b2915c6053416b807126910d5659b834f146e061c5b1875b155a0a34603835106aa3cbc29084df16890d561a78a37155a2cdc1a881fb030e2d8c3ad84ef078220644578c33168a0d5439985a7147513be59b834f146e061c5b18aad0eb60a34603826105b20b7c58d8ae31c42088c11a85a709dd1486556837308c2533c5a04355965e0a3460385210a322d1c36e83550a463cba290c34f146e2cdc0c38b63155a081c1468c070ec20d440fd875b04c214f422a85a7004e0b6416f8b1b15c63884111823509df233459443558a5a0d3c51b8aad09160a346038b37030e2d8c3b081fb0eb60e94282835509de2ca434a86ef10f913be13083b10d562f342904355965e05e4296834f146e2ab459b83510d5e07ec0c38b630eb60e9449c893d051a2b8c4f082df05ae0b94311881d102a15dc33188130f9213bc3489246869f0a3460383550ec216741a786e12715108636e852d11f90d3e1468c070b3a0d541a786850a661c8a1a7cb370a762d8c21092b9069e0a34603859d07762d1c2968b2f0dba16845da8ab91e5e0b8c1aa845503fa2ab41a88c33004e2d143ce89e08b431d6c1d283450d2a50d4177459d966e14ec5b1842125720d3c171835508aa07f42e9859d25bd10861aa80db084200bc2ca442186aa0a346038533272d0d561468c072a5216ec59b8b63051a301c2108ae306aa4ae41a782e303fa169c2d045bb88ba2d8a2d0c0270b3b0d44556435586d2275433f836906a9108659b8421069a2ab2210c251166e2d8c171875b165e0a3460382ef1036225c21092b913c2))) (q (q (ReplayFast.packedGroup 6 0x2c5c61043ad87060fe4547439f87f230721cecc6905b22f121c4c38329f50b2e1c18a8f07f20e2460d82ca87130e0c1a087af07120b6456294d3052229421c4caf129a60a4458c438783f220321c1c18704c60d0406f876b08520a221b8cc2b17aa18545f243558bd62a7a1a0c6db04c50b2e54783f916910a1e1b4845b0cfe0d52131cf091721097e00487f9087e09642e684db09b214dc4754259887e1be2000c3710af61c142dc839f101e20443ee87d10526000491f4231801206d46678c990582484c392422f9fce3a84804822f1ffe3f34134939b0f9e222c116900b082a401415284110c3a40042808cab200508be8048ea1045e1064802422f845a402c7e68ea10822324c80087cf0dfa222c8018b131fcd08b6804822d045e214c7b08fe71d42038c20c90050dfa400c7e6898b289a21aa117d00108223a82116cea11ffe105c8044185852a0b2c16382370e8a4abc0c2838e843f17ac1c341ff8a161b5c0bb81f7103a1eec4099577035a4c34276810b0bf907be0fc92f1279d07a61d58d7883c70a541c481e7028d04460888be715a20d14570411197fa2c0205dc8bd0fa2221435a849d0dfe150a044d55b0aa237f203ac7a91ae900260888009075a01d405d822303de08ba03ac3b3075a22d4004c0bb1a86002412c8dbc801307fc05d8dbd0b26350c2ba80891a3201d46d181e91b8a0c246d0803f043e1f343ba85af0f961f5c08480090b0e088c0f781e3075a50ac3658caf05061e24675805115ae25fc5be8a4b041e38220f4cd430112346401f8009017615fc6de859304b2087c3e8888503d236d4a338da10c8607fc336849d1b724c546e08d8f0a8e36ba0ffc6af017601d46d1822307620eb4141836c83d302ec6a18dbd04b2022468c803f043e1f4c3d187cb109a002432084971532250c91886f309d2142c0c88a591b7102268f9800880eb36f419f80090176088c1d781e303d20eb413180751b42022411682811b4a33c4458867f03fd08b603a8da101123464a338db51b8a15c435a8119114e1f5445e8d4281130cfc05d822306160a0432a4075801201d41f480bb0636098c19f82230762371474286b505022daa03ac0bb0636346405d8263067e088c1d88287156a32ba004cca101120e0c329865707660ebc32c8ccf051601d411680bb01b6085c331861d0012338c1fe8cfa801301d430e83b3075e333c05d825f045a15cc1e7803d0682355c1ce89691cea1f2c004800d0b6208c2331cd0d1ad62cc4724465987062d64329c74d0e82061c21443838176088c1d983ad050e094c54a820080eb01d46cf80891a120ecc1d78ccf1c8a380c1d688cb1ace51c41c18191011d022604b865280eb02241458a1900e9022614580890545195e1d683b3151d195674281fe8ca7022403a464f8ca237f231ec4d32909188e3ad8de88c4301bc0388a208137038c04d461f887e499a2facb17015d17be2f781a303423e7a2f7cf7322d9176608589d28baf27f40cf8db317d5170e64288b727e916ee0d1819f1f8908be117921d005516865448b2514890b9e8088e0120221064173459d8aee175c337459984ca3f4c0198ec6848b0914a2745959fe609c474e458b910a23422a3cd170956481c00980151b5108ae2bd822a8863023406884308007000c91f453b87ea151c4694115822a529a08bd2290016357208ac117022a2b32290cba91521140e0c386b8879749a4973409f8af6027a10ac215079514062bc924085af07ec16b44f78d4a54ca277c76112810b4e3b582d2872717a45e54217830e0e4a058c217016113268398a0a89430d2c5e944879f321c8a235c2151b2d0f0e22980a307864a4c61b82a484ff114c05181870ec2196c37183bb0a322374230885301d6334c28089f30b3209fa22dc36913a9114e0c382ad07260a8a214c639005e18ca1e4c48f1d550f0e94984610cb632ca1c9c20707260a84531439387260a841e484530852174ca58826701fa11541e189a888a70a241e4c3c90b8e10865e585ee87930a841c985c7084217b49438453079203ac1f5920500260a7c3728bb909ed114e15080fd08aa0e4c94385d3062210a417c8267051226a2214c2a10b8e0a7c063936c88430a8429980fc87272d4c2c187150e1e0a8454a85c7042a24bc351812086cf2e6c507825a86bf4ad41458c6a86a711fc0754331896a4ed2195c0cb0d010b9e75784131d45099601a803f1d5108ce119875b0eaa31c2119cc290ea630b204eceb3207a0cac04e8eb2813f01ec8f789890b6e0e0c2858c82813b3fdc81e809d1ee2104480f8853207e187420c809f205a378c81285b712c63f6a04ed03d0062038c119902500f602743c687d319263f6a119d03d192a104437e901e800f2224447882f0faa001c10f409f9fb63f8413280510b2600d42ba8c9508aa087c53587cb0fae20bc1198c8d013e3dc420b9019008e1bf41f28853204a122c81f92dd094a40ec81a88a109d62c0c214409f9fc2323401a8265043e1f3c44587d30f1a1f2c4178c950aea027c81f82e70657105c80c42e78dfa1764812409f806a3f84132821f0fa61e3464a841720321614a9687e3002640ec208901f201a294c04f9024851b10fc71c40238b8a13c46fd861f0046121ca0185510e3218bca3142618ed60d4a0a0c187028109065458a2114e20df4542423ba472) (ReplayFast.packedGroup 6 0x11b4229828b042e088c11b8097120a116c0878aad166e016c5a5410f86322f540c3815115e22b7c5798ad90592547c34a81751032207440a810f0ffa1eec403814b02a60c840d3932315da0bb40948aef08fa29da0a8c31917aa061c0f9814d039e016c0a88c1702ea043a0e7c319030e073a0a8d51f04fd043e40c88150ffa201c396832481f34a3400f802b00ba06140478c7d08da114c10b8235012e116c5ea8bdd16522f945678bf702ea07dca8c881d0f76351c0d38505025e54545f8405da51a00ac1a080a306ba0b2c94680f9003e0d04180808f0056028c1ae836902a2043c171805c821f4a3401580a314ea0da40874151a51a0d0401580a314ea0da4614838314e103e60b88341251a0f4c07c80a300560da453a815114c22a2c53883991775054694683410056028c53a836902e205441c38c291ae2043a1c3d28d0056028c53a836905c60e0e46b8c2a86ab30ac538922317c90d063b5801f0c1210a4051433389be0aaa195c35d14210b760b5801e85b300244f342cb82a22982164c1f715bd0b1e015836301450ad633c86850ad506160658029030909fe5fa805b18dd098e33d86890655091e5318b6501520252122c00901960b1c11b92fb0c1a184401492190cea140c1538a1d0152241449189ea840b08e44f741e3a74a08d45b28e2083c3273499592190a05073e6148be5275630aa0b8c02b28d2007a0a8cbe505c62fd2087cbbb18dd03e65a48935146d031e10185251fbe04fc66f81c481470a2401540959222243a015c0c7012a028c357801f251e00ac0658207173603e4a838e7f225e023c14a8171099e1642063c095251a007c01580cb2a0e028c357836d018e043c1938147048d043e76880c780120254946801f0056032ca8380c716ee028c3578abb17121d5c19f8207162e29e45c08e7f07462e140878b8d09be0c045c1866b011e04bc117410f9c4a028a04ad4fd030e007c04a876b02a102560c3801f0146291404a8b6f021e2d9c0f182ed01062aea087c01f0c124ca40f581e103ce0a5416480290486043c37489251399043e1218adb06660e4204acb81039e2e1c04a8187003e1dac304802925c217a42f189f5144e1b9c493824303d610a419d4095830e291422c80b9003e4a345bb81fd12d61dac05186af068e2d9c97085d30bd62e3436c83950f8e043c04a8b82839f061c5228b81017214c49468b77074a028c0bc81cf16ce0e1c55d41cf82f21b74274836f030e29145c080b90a62007c9468b7703fa1dac30480a30d5e00a497085eb0bd2178c5c689f5144e0e54378842920fa4ea40a58abb17361e9c9e740c7818e2c3a051c0a31716081454582dd039d08160518b8b030e31bc16f81cfa51a30aa063c8ef1691028e00480c7039e09141318ed1003e032c0c38207162e139453c90db0cd64d54051820529de0b0c13f8af105be4a3456f427f830e007c157807113f210dc1f9884109d214ac13f8b49169a2d0c2d585071ea109fe0c3812f251a3962131cac3003d081600f80cb26520814123c08f0fed09160e784e50012007c53c82070196541c5878abb170619ac9aa812f13f2138c0be41cf839e091400f8609270211542668707148a1394a7e931d170202e45bb81fd003e138c55d817d170a01b46e883b70041073e122801f0eca0546304842904cd031e0a8835502a2073c0638245899a00aa063c01f25f6031c10b939682a3007c3048151039f31bc5c582df05c230ac9438a8a82a3007c30686090c221d140148a030ce605442f6843901d505463a289b8818f14cc93a409589be2e1200fd28d0012098c1a083830f5e2a3c00f875907120d4406381510d26053c04a895707f230742298b15015219840a48a66818f0e0c0638957012b002404a8383151e098c3438154818f025400f838906820e0c3d78759151e098c24580c701be0fe45dd8c1d08a6023c5cf80a90cc2318453388530209031e00f8383151e031c1cf40df803e0e0c52740c78012025400f838304c60d0406f86ab018e14243b0874f0dc60e7204ac01f012a0e0c5938c70818f06441a083830f5e007c1c48263056a5244047401f801202541c18a8f06821ebc13180df176230a456f8c2d000a1d8459b81f3018e309426f8957025e091c12281cf03ae05345f286ab0e9e1b4437186e5184e300c00f8509035629b43da424584c60d041c187af151e2ec461480df012a30b40638c25048e001459b8adf09be255c09785a703e61d5c1d58245184e14b40bb85090f82170c9f387b717ca0cfc0d59487011d091e06183ae848b0024131834101be0e0c3d78a8f1852025461680c7184a2b7c0028b3703e61d845d883ab0a321b8c32d84df0e9e11844ab86ab09aa30840978bd50c7614c4061817327cd031e56f8bb1137e053c1238c2104fe0f0a04ac383151e0d043d780950712031c0a88291073d054663182d91785031e1a083830f5e02541c483ad183a534c26f8956812b0e0c547809507f22cda04ac383151e025456f845517620d043d784611842091461284df07062b7c0f983410f5e098c4ab850d29a204bc5f2835d2472521c176880b180502560048383151e081c1a087af04c64d3416589bf176230a456f83ad166e0ec44ab94d117ca139c355815d06ba2d84884923902b2028c06382b102a202521d8cadf09be30940a78247075f)) (q (ReplayFast.packedGroup 6 0x101c39b8735039a075c0ec872b003e0aac614827b185a001459b84df184604bc16f8a7108c2196a16fc06d012a4d440b442ab8a6230842978c250a5a309c20381cd03ae076400f81870ed6117c53884df13a201b404a8c23166e1e54097947e84f71bcc2978c25080e007c2718c2b16ae169c44a84df115e0aac35b42478e360ee2102c7450ff24c620c0ccef1b31054e10283ff02a6060494b40ef83fa03ba122c76b0c65081611c840083b7075404a41858be211420aac0eb0559005e00b8bc082970b7c13d40178722005c0c39275162e115400f8c5b15d6221c6254017802e2e0a08ec5cf03b5005e5e08391076a005c0c280cb07f21b240aa810f8d0a19e4340401797820e4400b9469076a1ffc065820706d2091414c82470296047408782051c410e469468c22856314e415842f18af60bc21c1c96f07063fbc247809c871342340d08fd4870f4a6404e83c91d590e0e4b78491093a446a011c283130a0a22004c0090045029e00480a682ab00240aa4149801205221bdc009158d0de6004866a80c300240304371801217021a0c0091389047e004811e866f00247bf432b80122bea192c009202906c600481b08643002478b41b9801206e218fc00912f10c760048ebc86330024739411d80120472189c0090b910c0600489f685bb002452142cb80121a8a163c00913610ac600484da853700244fd42818012269a13fc0090bc1098e0048980847300244a741e380120c720f0c00907b5076e0048552839f0024a2a41a780122e4a0bac009197505c600494e682b300243264153801253d20a8c00920e1051e0048d7e822b002447d410f8012484a07cc0090e9d038600489fe818f00240d78dd5036a253a051c00905620a7a04ac1f926b1017627186a109ca1d9c1038159019a118414d844d0c922f3c3a2860b0c1e486425b867509ee246202dc6e5137100ae0048114803f0174946802b003e051c615401f8146016c015801f012a153c2af8681053224a415285e31739025619f928d00ba03e461687510d5e043c02d802b003e00a40a883f9084229c40b88be50d2a273460182ad15be02b40fc8095003a04f40638a2518460aac61394af06e214b40bc88b701c232120a8c6af005609840c3802f05b9043e02e928d02a230ac946805d003e016c30483f914e203e461687451436300c36c83a70c26308429882330be205c45f2869510fa29d40fc86ee81f3001402d405d8146007c02e8609030e1dac214405d82a2016c946802b003e028c1fc8a7503f6268402e835d05964fe425087fb025222ac3188661050615a418a82ad054a02b41018e8680bb088c141802a80b74a3407c805b034e0b1c5948be517f2043c02e9370821f0cfc051405d80b6069c163805d0056007c40e810f03c22f72087c7bb01f2016c0d382c717f22ca40a9810f02ea118c2728bf0834f054c02d810f00ba061c94680f90466007c0d381cf074e08e40f9817503c62f945fc8bf727e22fcc36c95890a5e1a4c40e881503b650e440393bc83c7054c946805d030e03e4087805b034e073c11c81f3046600ac00f8ab3046a38842f88263100e202440a827f18560ef419f81e284ff0e9c13f8c2d1842309436c85310d26220213fc3512a31098e02e801f005608d471087491e360a2c0e7928d030e03e4087805b02a6069c11c817506f20bb41ae8336847308cc015801f16922cdc5a68b2916962d140fd8ab306a25464297869316824fdc40a41cf80ba00ac00f81cf046a3c6c710835d16c9073e02d805d0056007c0c28bdc834f016c02e802b003e069c0c2802b003e0cac5ee41a784724a340a981a700b6043c02e818701f208cc015801f039e2cdc0fd83bd1652205411a8e1d100e23c478d41f785160dea0e7c239251a054c0d3805b021e01740e781f68473016c07c802b003e0cac5fc41f780b64a34015801f06562f920e7c1750056007c9b8881d102a1eec403846326ce0a2c78d823509be2fc20d3c02b003e0cfc50885a482a7016c02e8187251a03e4119802b003e2ab45788adf159e2bd41d28ab3046a0b1c5748f1b15e614c42fb828b052a2b6436c9367100e202440a888126e21a4c19f8a1115d9016e946805d00b62ab416480f915ea2b7c0c3810f046600ac00f818515b2054c0a38af282a7061c57883190d2a26940a988152a3d054e403801f26ce0a2c95a92fb15d217c49a0405b875201740c3928d01f208cc00f805b166e30b40a881cf1856088c34a93bb1e363884610828b052a17c4298933518050546015814786d2028a02dc01f028e0a64015805d0686061c94680f9046607ec08783bd10321ff43d5805b029a00a41b4814b1c42088c11c831f0cea0bb418981291ae9052e0c386130b960a020a3c34300ba061c94680f9046607ec08783bd10321ff400f8f1b04460c7c176802b25f61834308805b005219d41e2410f80ba4a34015801f030a023a02dc34303f601740c3928d01f208cc00f83bd10322054457880700b64eec78d8e2105160a542f8810f0d2a051c0a58b2f26822d020a5c18726ce112460a4147830e1124638410f969631cc9b38c1680b70d0c02e8187251a03e411981fb077a20643fe881d0f76088c02d831f169631cc1768009003e032c0158147182e05d42318c5d04c6052405140f980ba4a34015801f0052061404780f918fa) (q (ReplayFast.packedGroup 6 0xf1201bc0c101b600dc081822b01b6030401b80f500120aac737928101ee1f2a081c2ab0afa0f844148873001214b4139850f0e06381a07bc40b109a03dc23780090556040c139801f1b85040e04480091cde397408182591c8503de00482ab1c6609cc71d40f580120aac6b282731ad9036e039822b00920024155852d19ea388c70d86ff1996384406d87cb10de144c0c883dd075e348a06dc04919ea0aac0048e230456386c6658e110dfe01cc29680f50a2606441ee8d2301b60edc45340f58556002471180c110ee1f5415840db855621342378e170ee602240048e230456386c6658e110182348c06d82591c19036e298852f00a614ea060ccbd04560aac060849919a103061158cd10182010c65440c180120aac1398cd880e70bc4039822b0112012400480c119ea388c70d8d2301ea011407b825f01b6385a158d2811aa1097e15586ff0aee11bc426843a81ef08ac03980c10112012467a8d2301ea03dc245950706f1030604480490556030412f849909260ac46838e5d008a03d406d425f806e022415583c3020603dc07a82731c86097c2058e3284e715f41dc40c1801234ec00480890092343c02280f50182399406dd50706ad030615580091cde126401b857d0a8211ba039c0db04560024155852d02520bc401982f502ca0f4c2be82b1081617641e48dc304e60304005807287a70bc417a816501b60aac0048e230aee08ac70d849d1b5609cc08b8d5085eb0bc40c3822b00120aac17a8e231c36379424e81491b56387c297861d04ee2e5426f8b9885eb00cc1558129056215f4004852d07c2208c426840b15220bd41e4c2ab0afa0f8441488730112040c5ef8e5d078b390c12c8e3287870aac2be80490012343c68383b988662f7a1dbc7d5075f21ec6a843a3837612e4015439f8a4232a217ac4171ced0bc600f8cb0845714cc04441338a423392081c4231076228a044c0490556191c04481330456159c0818851093e42bc45c428d89164d52115c49324862142099c0890092191c155813310a208ac2b3846f10aa1f549aa84c3117221ec384422b81120124323813310a2011c25583e48267022415580090c4e15dc2968709008604cc2b383e1104620bc21185bf09e2128c62c4133808608aa044c2ab0012189c3f68089020621445ef8873105225f4384410385560124323804723e622e41f2852d0e12148414640898556123c24c849d0ace21441ed88b88093012415580090c4e040c3f68709011222e424e826e81131bfc1cf88510266159c25882f10112158a178c7f50822200a081c0490556002431381330ace128c38482f110a2040c45c811b077a16fc25b84d30ac610243fa42f18266159c2a383bd0b7d040e0998567094615dc04b852d0a5e0f7c919849f0746208c41484f11c321dcc081888519021f8426982f52882158c1e48afe826704cc4288d6312ca1fb2099c03d2509012617881330556012401e857707c220a44398bdf105a1f5497685331ac904ce1e983ad07860bc402482ab075e0f6c0998d131a660ee45ef41338556012417883c3075a0f4c1d783db02660edc178804900120aac29786ff17be21dc43987d5111a21eca478d41196613bc1e241339ab2390c6958bdf026621ea1edc4b127bd0ebe282854709560f8c1f28e470aa2331400a92b70822134c1d743d3875a0f0c178804905560f4c720846f10aa213c3ea887117be390c6c08d2b10f635621e9c3ad07a633bc26f800909de0bc4024809705562c2c297845f08c22a1439b81cd03b21cac2978c6718ae318c37f8517119e39746b28d1d23dd0f4e37583cf89be33ba1e4c34b039a075c3958059119a4fe420893c6878b317c23c8c66845708ac23743c385e20aac024853117b620fc4398bdf0a6635941dec53117b6554c42140598a6214bc02c42f185e214cc1d543b78a62359497687cb105e2f6c72186fd1c6639ac2088cd08763390437e84111c5d0bc624582ab0932123c24e82f11c2e47cc69742f180920aac37f85770a620bc41db91f31a4e1bf41d843b7801214bc7068d2309a612242778c6685e30edc6a886ff007636ac65e936b10620bc21dcc13325d90bc6298852f00a609a41fa854505e10ede8f983b39a6e104465143b1898e34aa024c0090762388c024848b19dd012600483b11c460edc71d86fd1c9601244b28e6e809301ec00482ab0a6214b41d984251a7620fc02484bd0ef6481c23785512aa90ede0048e77082233621d9c07b0a6214b4aa383a687630aac2be8009076238ec1d98e6504b2392c13c84990a6639ba1d9c0090556124c237877b0a6620a44628e6e876300242048e76875f38a42a38e32875b007c6d543ab803e36ea1d3c52d2a950e8e32385bf10a215f424f8278873f14b4462849914550e762528d00851b12942b342799cf620ec70a4009803e002212cc4d304b100261468009055504ce3ea8876801333b46a2857f007609e46dd883d1b5604cc43287cb0fa620bc4158e7b07c236c42458493001236da13cd2731b56161498e83e70916346c137c99110f509b61368ca904f235a2136c26f04da3352158c499093e34ca146c2a10556024400f8d931b7e214c6a28dab008621e43e5882f085636c414684091b59024600f8864811b294c21f808d01220ac2155c01f1b8d09ee56f8531184214bc612852d184e) (ReplayFast.packedGroup 6 0x6e6272876503723e9401e863283734d5401e818700c6017c0328d3d0372094c3b286cb0e46138c29c845f144a054a115c3130c3d07a63a1869f06f507862bd84710dfe4e0a0ecc0f90dce0c620ebc01f1fd1074e01a8c1e839b116462541c1a2c245948af906b027700fc09d415786ee1e1c67340339fea4464019815682f73e047b78fcb23be04ec7de41578a0a0e0c7fa912720c204ee23887d30f461f2c4268a991522142c91840e3a22a038c7dc4133992e092a092c44307fd048e01489028227416c88c910b006a1302004c00903d103de004924a81eb002490740db801250e2067c00910f903060048782817f00243c0409b80121e42048c00911050236004887e80ff00243e44073a56a033a02cd0451d0250ba01ec03d00b2180a01ec6cb0079016601e8583242a00f43658059007a160c150826704a609fc0e390a100e601fc341830f0a66138c22f84851c72008458888b11eea4aec21b89f905a20dbc69c942c80ff00f412980290bc601cc0f085830d3609fc3168765155214cc29c81c080e712fc4cf802a80b300f43658288807b00f44298049803e2f2201ec187005217a42f18765005e265a01bc1a11fdd002e8e091b7287a408a004c0bf0016002401b803d2856383201ec0bf006e026c71b40378122012401b805905e20024298853300e602347358ded1cc209b409d848d1a6e12fc01e8e47087e378c1428b8e807b0bc46f6813b1a6e002403f803c811b026c01b4073806e01cc1784049806e0bc40248073882e35a2024c0590092156c12b4049806e01641788049082e37b2024c0090092129c31e4049806e0bc408d812527361f4420b88051a6e37742ad80c102ca05ec6c5403780b20bc4004852f006e14cc70f8d511bca386c13880491c2e129c269863d0ab612141428d7d2786373418d8b68809300dc70f82f11aa209c42ba80591bca023400480371a4612fc70f82f11aa2324c3e5884d009201ca046c16502161244914405985e2002404686cb006e214470f8d510a660c3470d8d230182385c02c954310a9030629980090ca2129c269863d04b2120400e812325ee352c202408d85e2023420b87f4811b00243658533061a026c7358d370182023473040c19ad203043bd882902ad026e20b82f0811b129c26984e68113018c00e8045035e06d418f40758af648fa039c00900e60c2c1f48dcc80e7002c0048d1f1a4500f61858ddc8017024429980db01ea024403980890a5a03dc005803d034214444378873109a20a402c88d512ba01d40468e3680eb03d40488e3b04b2399201ec07502260222005c075013634dc0398089007a14c4296852f03421444437887710e61dcc3d288291c2a14fc1fa800b027103de6688d6501ee01d469980db01ea024404487cb109a102caa48e3304b2397207bcc931cd5036e04480db00ea0224699848d1a5e03dc1d98d2681ef03d412c809081eb03d403a8073011214b407b8e431a56068424d851110e620a44ae8e4681ef03d40398e7b107e21cc07b808900e609e42b980751cd60e9c69b40f780ea022407b81139a6e105c65140f781ea022406dc49b0755030624a9548817f007c04d8dbe80eb02fc0948091001214c429780c100ea11845748c4d0a664c1c4d5830b061a4a3c91c808f04f604cc5f74075812204a4060801f017e01cc20387370a6207340ec872b00ea2ba4510845f15e2233c55d8533260e26ac9d8827b011e3e546fc83bd1a9901d6094801f080e07340eb81d905be14bc542801f025200240eb872b06160c3491c928f14c209ec1a180748183007c20385310a5a07340eb81d9189e2bbc23082df150d02fe0948091080e14b40e681d703b202fc230801f01822a1c16f8aee818326ac04880bf087e036c0448009061a4a3cab6808f1bea102c65c40bf81ee2e9c4d580f700120c3494780c101b614c41dd956d022648e405f8af7185e1b245fd81338686378205fc0db001255b407b83bb061a4a3c09486610e6214c40e981cd0e5602fc0998b39186a30143de40bf80121984398853103a607343958aaf15fa02fc3de413381ee0eec2988c5500121984398853103a629045a0411380121984398853103a614bc63a8b4f18622be45208c7a81ef024484f844101ed040e01482ca81ef171404880090b06036c22f952500521d8438782810ad6325c3f840f58a66024206dc30b0011030625f800881371024044c00908fe0eb2018c0310135016624895488093192c0898476806f11fc004c52d0556012401b800900b233840448ce51a16327464987cb109a104467c83e507c600442a684051522134c68040898092002401b839d0092002402c8ce1055614b40994073803e33b2004c037051a022401b80090556490c9aa84a500e6030406d8e611cca397466583b081b70aac23788550faa03d406d8d291cd503d60048d6d192639da06dc2ab006e0224aa78ccb1ad2356420886fd1aa9030603980370112490c02c8009055634ec69b8d331996104469586fd1a4d01ce02c8ca3006e4d5401b82ab0a5a0e7caac4059a3e600de044804900120aac1158073018200dc06d8cf51c46386c24e848f1a46385c6a880590f964a0202cc773105e01642118e1080b3046c1ee82590e4a383402c8d7c81b700dc060822b011200241558499092639bc72e8d6525021f2c417840b0846))))) (q (q (q (ReplayFast.packedGroup 6 0x1874089407780ee02748dd916b017700fc6f740778dfe01dc79c8eab007e130203bc6ff006a01dc26091b880ef324c3e7888b04e200d437f821d0fa2221433785430a9201dc80385a703c101de2d3953e80ab015481391c91c9a3d048e291c70dfe324c13880bb0fa61f443e787a3110a204444588d3040a1524347863f0d6607040d1953f074204d430c861d01223b0a02ad2150ada025c1f6805500ee02748e78f47021609c469a81a322c901de1f68097242a15b402a82650dfe01dc754842f205501de786813a80ab09948e58f43239a40a4138821d096619040858d350f961f44380922903e621344428a9108e604640bb941f14be06b2005c4b5097a129424580e70ba611fc1f691df03ea0f5400581572396421c7a191cd1f6640a4728856f192609c410584b30c82042c3e58d351152279437d86f5109a064c0cc81610d6211cc26884cb10c6217402b809b019e432406e807700aa02f415d80c482af055c7da8f791d1e3edc7b382710275055e00f911320b21bfc00f8a731fd9002e0fa84bd23be12d4252848b01ce11fc37e85ff086a002c0b381ed013a042c0d08157003e44320f6c01f09161bfc046905714e63faa0b3c1671eee02347c14167803e3e4c0468fb102ce07b2046c6ff09d6228441f88730a1d002e1ea91df0ba60fb400589931d263f047b58fc51a062a4c7be8faf192612cc0858641041616dc3e587d50df61bd491487c3109a05842c6858f08e61344430808c80170f542e9800b167a424c7eb8ec9212e420408586410b6e01ec5ed883f0ef611cc265805720920834926400b80163d548e091db17b648d4649400ba5da19041f687cb0fa620bc42687a317b6002c8de8f3b204612cc45489432462258498787df283d07d625a84bd094a039c23f81f51f7240bc8ea91c5211a21ec37e85ff0f9646dc21a8c9e83eb11fc24584a5097a12d410c80e703ea080411a86fd20fe3ce48108991192508d6813908504de4722100c47f0916129425e84b5043207d403d85b7040242441c486ff0bfe10d4213883f10e61452100c01f013e09c477a41f59ef63efc748827112963e720b3c167027507b67b386fd1ec9059e0fa827121b63a3c21f8e8c81f7421c37e908081cf07b422a85ff01ce033407d40e799de137c02b828319de12d422a84df0ba6097c27285ff066207b411a84bd091611fc22a85d302ce080459d80e71cfe092a073c45501ce168488e41ed846a33bc25a84bd08aa174c23f8047047e18d426f83310bfe015c17f816705062c5c69e8201032241748908ff103da09d212fc2d30bfd096639f844e84af137c19884e518c630a4578837d18dd08fe90a856d046a33bc25e848b08fe007c11f824ba0be3fcc892813b02161bfc3208ba31da2227c02b884d217d08fe00f823508fe186c20c878b1df908d667784a5003e445c20c8ef48457007c7c64219a11e3eec81891d104de475a104cf4d1d623d6c09d8f52815f011c05788531f1108162bb85430cda1bfc32091c483ef07ac22b8b05188e322c1be8c8683d72bf461a8c7f06fa31ea0f4c01f1fc906de194898c82df51b4560835116fd03fe388871701f1032e0a781f900da03fa02ec16f0ed6061c51b805d01962cdc556801f044e11645a081858c0e115431c416f803e032c59b805d155a0d443ac81fb07822d242d3832d193628dc58b8bb2819706dc556805d0d2a007c1a5816f1692169c9d588d71476088c51b88b3112e061458d80cb059a4eec2f88bb316ad061602e834b02de2d2400f86950b4e28ec45b881f1d862cdc3b788ab0ff649b446b8a37069255720b7c05d02de1d642a58b3682df061c51b801f2a264a3459b405d9696017400f8187146e2ab40fc806d09c62d140a780ff29fa2d02090c44f01aa112a07fc459043101765a58b4900ba07a459b875b155a0b5c40c87ab069a07ec11f820480bb2d2c5568b4903d22cdc0fd875b003e2c3c0fb805d067e0d8c7618b291032206c0a687ab10ba225c2718b4503d64ce499d816f07da103c5a0862908c203340c2405d840a08241768b4903d22cdc55687671276007c26580ff03d62ca435092030d9e088c11a8b1b024201745a08bb324a64e54abe41eb829e07ec1a186991d8620643d5885d079a05ba07fc20905da2ab45a481e9166e07ec00f81eb16520d0c76180ff1032009c3fe85f10bf2501417b8b1a83d72ab40a784cb03d22cdc3ad8767003e0ce490181eb046a08f402b8b1b0cba2d0423084510c16179a104cb4904120a2207fc0ff1765082655681e9166e007c19f83631d862ca440c87fd276e08120fbcb4b161e2d2451b8aad00da11740f48b3703f61d6c00f951316520d8c5078b4d03ee2c6c2fc88210a521e5c111881b24064bfc17c808e83ef0d8c59b801f046a480c17682f9165e0d3c01288e7102a2d0440381f7059d08162718b4483d308241b58b0f003e2ab42d581b980e23be20dbd4a3165106be03785a905c23be2001c57f0c82559c275889f114e21343ea800308e9024640f8090810b021401e8930810b13940424089840a0cda042c03d26aa1b2c042801f0b1206da042c1870eca06e40448085036a06bc1318745007a50c2042c1b907461d940c38089045647cc022803d005234f4057802b06ae021c04284e1272e13f402b831d04a60c1c2fd408980521a740f480891a79) (ReplayFast.packedGroup 6 0x161401983e281cf02dc3ad94c5102a038e93682bf0509037629b8d6e809f0efc97f804e81ab14342858c5881a730a422e8a70819f3bb4a3e8eb8818b377c1a340c1a0aa3ae420b905e817b548c49940af853a0e2a053c01f1dd10276350878e8137325c356409180e228b2046c01f21dd01f600f807b91fe000c5e4407980ee0f1c01485e50bda1c6c18089f505120d1a03bc533107a356a034cab3176101060218e98807f010401f91e080cf18840e54061a45e0252027c7590eaa322a023c69301e900ee6ea81be806f00cc00181808067007c01b81870066137c27283310482116460c4033806e12d42528003006600dc0018fab0c0e0fc431a403982663b4201bc01f096a000c26f84e5066200dc01c8bcf06e61cfcaaf8bb304ae07dc22b8ae918a630841488c4c80730cc427284df003e095c22e8240806f12f425a800b038900ce31a8e6709f613fc0f3921b139100c68f983168017002c8f98ea4805b011c696885324861c8a005c0471a5a002c0a4800f005a52fc745836d040e04040239243242a2f3c2a685550e7a0f2c591402d8016011c69691f32a5a0182009c01f1e01002e02392dd0015003e2729354801702bc101800b0052011c69691f3242a0a0c0ef89b50aa24fb405383148017011c696800323e6490c4299355242a153c27280af251a077c4da82031db204fc9f6800a801b007c5c58abb044e2dda005c02902e200b4152806701a6382a001c003242a153493d854f26aa214c26f85ff080a035400584610a7234f49f682a502fa382a005c5ff000648542a6935509be101406a801b0a9e490c02391f30bea080c512853d24c20962001c003096a4c741564003806200cc2c29205002647cc8ef931d0916002c001847f001a003c01b80390afe559c3818d05114e2a643ea88c71cfa09c47b64039813a16ec08581390f421f44a16803901e62b2c2748c37297900e674b82711f9100de23f91f3006600c4001800b001a003c98e848b045a042c01b8fa122e23c640d0857504e234d201bc48b027609444e5899b23f1003e0e2800f143e0172007c0391eba069402e400d838a16149028013263a122c007800d1efa41b47eb819f00b900368ef83ed001a08b46c4916f22da042c2388a990c8215fc3e587d1245221344428a9108e6046436b941f0d66497c42d400d801a02748ed8fc502160b12006d1df07da15fc006810b006e335c3d08fc10fa2324a006c57f0c8207148ef8f6b206e34c4463827112c20f443e587d10f9e2a6435986b103d21f7440887eb0de61bdc006803b072a013c7f1807905264ab45ad85bd012208a2027c3b50de6085c5558a33145e0a54011403b87360dbc15185c728460a7c30b8ff115560abc174400d95321bdc3798f6b118e1f3c3f587cb109a1f74698857f033a065c1cb839906b23fe401d800d021a013c7f18293255a16f415780f7133a0adc572404fa846185c1eb8aab05d500ee7b5857f0c8211d423984e9099630dc02b902315ca014458640378c820f54085923119d2041c09b85ef0336340c549816119261f2c4269445152211cc274941f186e218c7d7804f013500c6005803708fe00cc2c29205001e47440188419238900c600580371f7247cc817847f23aa4234019931d09161614902800f23a2324c3e9878d04e215c437e91b701c6445403d8117006204ac0348b0c8073068c02e4037806e002c11540378016007c88b803b001647cc00f8039006e017201cc077003e00cc98e848b23e6002c0c88fef0072324a03bc01f0016416a01dc01f00661614902800b08fe3c0a019d1f30016000c01d80331f7a40cc0d08055838a0172019c03b0016000c23f8cef091612f41e780571db6477c0bd803321323f64766909d209a1904106805100aa420c37e84192115015608583d500f61de45f0403399de12f4245800308fe00ec1e7800b00ae3b6c104801f006500ee005800308fe3f0c84a91dd23a633bc320848b097a40e48ec810b0076132c23988550faa324c7a9403b82160f5484a803b0416015c86689991ea6014423887cb109a083c3b88a9121be01ec2748cb3237d002e26984a50385000e00193550ac9000e23f80030016007c831400b81ce12d4001800b01f616dc84984a500aa1904245905d0c3a41b4380859c80171294005800300aa48542b684bd01ce01f437e807680fb1294005800300aa48542b684bd091617fc21a808d1d8a3f444d1906880ef16647e98d0520d5015600f905a800711fc25e805500060c5202ac47f097a0c5a001c47f01ce122c25284bd096a002c90a80550bfe110c37e856d008e01dc03e80bd018208bcab38003114e3a9c3ea9280818300fc682813b04a249c44e540bd8dfa48542b6809d021602f48e18f3f22ba09c412e40bd803e02ec879407d87aa0cfc176820b09160fb405e809d1eaa470473891db22de042c01f85b704e248a469a923f02c605840c881950f961f5c0628645009e03043fe8323175a433c0329271133a0524566890c809f013c03e8936818b21341ea87c508e6164c2658057219d02f61ea820b0c8202f41178f1522b236248b68dff0216324c2db84b30f961f443e286fb0dea2134442858d0b1e11cc067885d2452507c08c40bd91a2229c3ea928110f63ab203bc5d3091601dc8e8902f23aa3d248db916704e200fc2db870105aa)) (q (ReplayFast.packedGroup 6 0xf400f811918ba061c5418009044e0e4208cc03d030e2a0c0e68119030a00f208cc76b007b432c5c1801f03720022001c129007a04640018252807b18d4733811f024a1cfc30381290536048c095836d007a0a8a095c18726f234f4151411f823e04a631a80551b31048e08f86350bd2178c09286070c12048c6ec950500360a7c63281dd0f7e138c1b64125a702261a08fc635023217a4014811f0ed6111a08fc55924f631da08cc16b1d3d044e52a93ba81cf0b6c1cc80e6820f13943b383410d9d03ee00e818f047103de19a82f9297208f48f586ed0bcd03961a587b281a33d5c13b826b1d9902260dd80e5028a02249b2808509cd02260a280e509ce02ac04440a5888a119a044c6cb01ee002c2c480a50d8a1b340228145060e039401481bb036a14f4233813d133e031c06880fb0112120a07dce5504260f640ec40f7828a03949d080eb007a139a077c03d010a18d2072c4e3251a03941b6899f05050396183899f1c39038603680951072107a01bc455006d03561a6814a819b0c4c27c40af8dda02ba050c5970249010e02181d2813307cc1644097803e090203cc1bd01c9018608f80e0809f1174036958103aa07ba01dc45d1c7a2f0405b80612791009e02e80d51292317a004d28d009e288404c8009158a009c11180ef15e2007c01d881b00f2225c1b4821115e500ee56f80ef15e2273c177402781de2bc42fc8adf08ba009c57a8753003e22fc73187e90ba61e646538e0480130264004805d040603bc027801f15e2288422e807b08ce4a3456f802715ea24549d193bb256a0b0c56c823705160a5c36c8395004a205440393230c564d5c577932f0a36025c01d409981de013c00f8af11576019c03bc5ab1df10026077804f003e2bc4510845d00f6119c9468adf00122bac0138af50a1a01dc033938880ef007c0138af5073214340778af108ba26ec40e92650132205c4488077019a25cc5628af306d201e203bc01f004e2bd44dd881524da0e640778af108ba244c48b872f0db21b5436993270d2e2b642ea85a327461f0c56287e505264a2a027cb17251a2b7c0048aeb004e2bd40778af1003e2ba42fb845700f60fe402e850d0732013c34b8abb0a660a0c86d8d5e809f16ac00f84570d2e0fe402e4009809e28849468adf03fa00240138af501de2bc400f80a100ee13945798b9b17aa169c07a8ac503e202dc3f3839501ed03d6559846700f503360778af1003e4e8c1af8ad881430cfc03bc4e5009e28840778af1251a2b7c00482fd15e5013e0778af1009e1184574801f09ca2bcc44d8106809f01f4004c02715ea03bc578891508aa117422b8a2115d2081c06684e5251a2b7c03b805d0a4a137c5e78aed0e761cfc948845107da015c0278cb300120e549f48ad8809f060c8fe847b028e08e425480a11bb500265798693074a03bc578802715ea1d4c00f8aef142a1b5c56280090bf2218403f84d1102a0724027407788aa03bc578845d14421394579845715d20334245802715ea007c4dd8399103207fc42e88af15de145c5e7873d0e7e137c228844915da0fb402b8acf0d262384268833f2a39009e03b866101de2bc40138abb01ea2bcc9468adf000a017416482e480ef01dc3918505251a009c07a8b9b01de2bc456f875b003e00142778c6100ba2bbc56c808f0c4625c440a8129100e497418a407781f601da083c4df15d901de9468adf01de2bc401380f51736007c002805d0c46206c44b8af31576174c0d780771af6288422a825481eb1d74946867f01ea26e44a086e515de2b64083833f02260014047411395be03bc578801f0e1a205440394db2645041e33f875d01ea250457789b90dca2b640bc93970a0a215c0778af1251a2b7c3ad801f000a00c402e808f05922e946908097103a1eec27184e503562bac19081290bad03d648a80fb048d009e48a80f5004e091c22d402795e6009c510928d000a01741648adf01de2bc42d3845d0226023c47381f1020e2ba4562811795662f52089c0ef15e2009c510845d15e603d49468adf021a2f5417e410daa4653749a586a90fe5041e0778af115be041622e82fc80f3205493685f9270a22fa013c0270eba2454143402795e64a3407a800500ba0b2456f80ef15e2007c103802708aa4d3412a8fad00f20414874861b106a1984533410581ea4a34002802708aa095403c8505269a2bcc02e8adf122a007c5ea82ad2a463e241528097123635dc35487f315b1009e579805d05922b7c0778af1003e01ec2308ae90bee226c2d38aed0d2e009c047948717a903d61b480f481f7015408240f595e64a3456f80ef15e20cfc00f800500ba188c40c88af06ba112456740efa51a061c5108adf03fa007c07d8af301de2aec5cd84c5103a1e6446d80f481df03bc07ad4fd15d103be56f80fb15e61d643b58187144207f400f84350172041c02a8031067e131440a926d08b203bc04b8adf030e4b84153828b01e9042e00f8be8820f10d400f8be921b60a0a07dc1870066117c5748455020e2b7c07d8369144202e400f8abb00ce236ca0c87930e52211421e83ef09c62bb2019c0330c69041e19f80fb89c600c400f81a904a5012638283be806700cc02440f784460cd456c40f594422b1415e8ae881e7007c540403188fe00c202ac5850fc60fac005801f07ae0152019c01f00f6) (ReplayFast.packedGroup 6 0x3463b5800327323b4412280391b3625d4a5c8126818b41cc06884c8815f0e14012408789e20a3c257855f09ae37ec7ac81b10285010e160868080831a1c33f84e7000a021a01fc041008600fa043c015054a02bc093867f0cf21a1400a8087042a0314388871701fe040c355829902ae4a341b640c5810e02bc184867f0cf21a140a09377251a058423580c506d9058614188ec82b70fdc8f14141802a1d8439040af8d0e0c2433c8685257a251405781e50282256401441579f120a940c6828282a32f245f4843f014503be0778260801f003c62040d3801e034a052c00f014900a601482b4817b00a405e40f3801e03ca048c00f0121052e007815a829300a47714147801e0d52063c029018d05160148430812f003c04b41418052137209fc02906e104f60148ede827700a41954067801e019a09cc029144d04de0148674826b00a44a34133801e4cc2095c029126504a60078bb6824f003c69e4125801e28a208ac0291231043e0078acc820f00a408a4101805223d207ec00f148903ee0078a2c81ef003c53040eb801e2a2a064c00f149902ae0078aa48153003c55140a3801e119a046c00f14e100f60078a7e802f2a34007c00f01fa02ac00b403b823203ac046402d807624b200bc00f01fa003c051865b04aa1d841038107005a005c0a4871101ee078c01e8b170806006c07d403d8146003c12a8107002e052438883090249005e0518107002a003c10394bf02e249d458b865b04aa1d84054928d0052032418486cb0e220c3400b803d021e03e2064cc6118764ddc15240a3a51a003c07e800f024e2f3c39d873d040e27c4083939f162e49d408080c902523b2c0518149025605446a584bb021504ae1ae81068147003c08080c9020e00549cf94bf079633342ab838d01460a92094c00f297e00a4083828306da0cf417d8904824f007c229800f24862f22092d39f0719041e01881068187030c012411f8006091208cc01f1dd500e600193990071043e26a84ac820f007c0078bc881ef003c6cc40eb84ee331a06ac003055903469ec8493093e409a040c22101021f442a4858a80ab14cc03d404d88aa00ca001c055003e2fa400a804d01d600540018e9f00aa094a001c607002a05f49dd83f723f2000c31785e9047503160878a5506090206380808081870024097805c80e3002c045404981a2502a007c0f7001e0314946846108aa061c06a800904b62e6c6ef86a109c600c41b381070a6613944ef802500920fe4038834d00ba271c28e40498466007c5c48b7717022d745c28b8d03f6030c1f7814f0836260c3bb8417102a01248bc410d8b4e16ac5c540198052006206ac00f018a4a342308455030e007c00480d5187a2dda06ac01f03f603545c48bc718a201c40618dd118c604349368815098a138c637410d803e494c112822322122fd206ac1fb003e3b0c40e881b1096225c06a8b8116ba55f44718b8509c639fa06ac01f01aa24045df40f78512003e00a800f055903160078a78802f1d2400a818706da0c2415285cb0679003e00f811f001e0cfc07b8461030e436c7688b89015604340628aa7157a005c311410d88c24a3407b90db1da22dda062c46101ee061c86d8ed11712003c19f8ec31702005e40d8897103a212c22a846101ee0fb486d8ed1030e2e242fb92a516ae2e2c272800f01564d5401580170d96394a007c01f018a043400780f7251a11849718119023f002c5f441199bbe096a086c0f7251a118400f90e700621c2a062c00b01ee4a34230801f17d2031498240f785061184144814921b650ac08540f5811e08ba075c015051103a671384850621039e021923e8117005415640818af6181201fc03f1f9d00f608094bf273e049a01dd251247d00be8f98b2d070d006612389d4802b006400a803b030e00bc733835d05061dac0b58a7a803300ec1c98015002248140a04015802a039c1a9401581ce00f4074839301d6006490283e70ec600541ad8081011503a633280e7800600bc01ec187007701540754025823e4a34086817f007a0da40048031251a308c0868a83023e316c22e803d04a2007c01280f503162fc2012d28d18460434541811f18b61d6c012805d007a2f0401d80e70ba6275462f4025821a2a0c036811f18b611749468c230eb600f400f800518be0464a898bf10d4203dc6078f37004a1b64473881d102a312c3cc8807012a20840e88bc106fe184c14580e88233001462f810d15064a34611811f18b6007c19f804e821b4a34611800903f6047c62d875b003e043419f83c1103222bc01e836906ba31742248bf0821b047c62d810d08ae2c5c625410d802e007c03d8461189604340618118821b4a34611810d18be0fe4088c39900b9043601e8031003e4a3412889d90ec200140478287021a04440c44119803e01ec2308c4b251a308c00481fb002e047c62d92ff03e220742d3884b18ba367408c412391ae002208fc1871506047c22c94fd1895047e0c38a830246308c004801f044e047c62e4123830e2a0c00481f900da00f400f81c706c253f419f8bf11896397c22c9351241103562d58950807b00f45c1801f0012133461180d51506061c58b801718b6312c2fc85ab08ae21b206ac01f099a308c06a8c5b023f53f462580cb0233138c62b40d5869a237c06a86bf1782088c9dd8c4a807b))) (q (q (ReplayFast.packedGroup 6 0x142048c005251a024404a806f014e007c1a68077008d02560028b8c8123007c01b8455251a001419f809100062b045bf80c90eb601b4a0c81d5027d0246002801f00de3be42d5804480df01bc048409380a20b8c07d408d803e00de01b807a811304340014073996601ca001c0031711021e00180a4810b000c0aa407f800608ca03cc0031da501d60018e7e80d7000c094406980060492030c0031665017600187ae80ab000c05440538006028a028c0031609011e0018c46808b000c63840358006322a007c015001e00b60168035008a47cc38e4045861a0fa45e48267008a3bb40678be90c9e3bd42469388808b000c133828917120114a3e841717d2193c88b848d0a664472022c05923de1f2c02290f7013e14cc3634045a1fe43943eb841121ea378c855830b00a2329418d90e0806b3e4c1f4824c805b47cc02c80551dda00d403090fd0dfe00b426090f6805b01a402c805500c243f437f8eed006a01742bb8661005a43540228f8b25da4c2c3e587cf0a8a15242da85b30ee6222c7d488f30eae11546d385df195610d487a841100a6011c1fa4045804a01141c2406980b2015403090fd0dfe3bb401a805d0aee198403d802d21aa01a487592810fa22214ab390fb008b046c02285d10126003c099814501d206d409a93ed046101a603c8723002d018629980551dda01ec20c90fe80ab018402a83a31791015603080591b1a124c126806900d6105402a406b9dea021c778406996a20152030c05d004a1264852405d891612f425c84a91b1a01642bb8eed21fa43ec01a86ff0c8219bc45387d500e90166891851f00160ab2026cac100da0322006c47d09aa073a001c01f000601640338efb009a3bc42db800d0c2e3ae41c08f26809b53f40068003161500e605a80f080674184829870120c5003601c80330a72021422a80590f7e003201cc76b02ce016401c801b01a2013201cc76b00b200e202dc02f00ba0e642ed405980b20354019800305064d5408f80ef2475003e0448045001d016606a800b003e00cc5f4811f09be0282026c0030549001e2db826b000e514a017c009011a01645bb81f9009a016c615801900d230a41198465176205f4046801f009a30940658c2103f201a4614805916ee016c6158019046611945d8861301ae16ac3b3806b08a21394299853900c20094017856080d3023400f804d184a032c0a6405b811a007c0268c250196308402c8b77114a53f46144059809a3094046801f00b230ac02d86f3000a017404c8009029e01a4614807f10be218c42c8837112e1ec4455806d01a6169c5ab842d083e05a431285f30bb901fe02d804d184a002402c8c2b282611a403f840d187e0fb40348c29011a007c0a580cb11ae30845f280d70c26478c65993e480ff002402c8c2b00d230a402d808d003e077403f80251f5a052c22a80a3022e048203fc04d00b255ba034c52700b70134612808d003e016ca7e8c210196002202dcc2d1852007c02c8c2b009a309444d8c2101a61d44349805b16ae224c06d8c032746052a02dc01f00b230ac0268c25113630842d385f917622acc0a3800880b3023400c8c2d009a309400f800903f2053c0658c2129fa30a4069823300b62f941d4869900b22ec405b85f9012a1e4c93680bf00fe036c94581730da2300c145838e80b3016c046801f009a309400480cb184201a405c805723c61d9c3098743019a4f8c11b80d7003e1fbc27a84f309ca14e401281a707062cb402c40b9811a007c0268c250012032c610861305b20a22034c08d003e0134612800901960dd202dc08d003e01346128009019630840348363011a007c0268c250012032c61094fd01a630a405b809501c61e4a026c4e300b604bc02e8099009a0574355808d003e002403680b90ed653f40b38c211762116407940b980b6034c0b5405b8012016c61480d309c630ac5cd812280b7138c0468b77185605342d68009173601bc00f80b908b2025402d80e10f2a22dc3d587db0d760acc996827c825f138c097815702a205ae6148c2b00120134046801f0296048419f8a1082a304bc0ab808d001207e4026815d0d56007c0a894fd1762308403680f38c0248243c9926d01e6088c1ae833a82af02340ab80d2825f04bc069812f011a055e22c814da9fa3082097cb9b16ee002461584df004a0014616808d003e16b402d88b70571048e046801f02410136271808d009a002403681f9000a30b45f28c2b0ea20ccc072404d89be0094026805d011a048c5d880b717ca007c097404d829a0134614414d8c2e034c30b8123029a00640a5414d80ba02340918bb1016e2f940b584e500ba007c012812f80120534097815682d730b45f28c2b09be0094a688008824705446148be5011a138c0918c2a82a31dac0b341218b4e1d5c02d889d116e54aa02dc79b0f6202540ea93ce806f00dc5e440198032139402d83e30cfe007c00a87230a662f2202dc54d0cfe087c00f875d00b626cc4ea816b0e3e0b742c2853302a2048202dc551141e19fc00a872300b62d5448492dc82d7139433f875d13661c7c2998180815b15f4503404b815a012a0b3c00325c105860018cbe801b003407e415783f20b7a0a1c70f0ab905068fc81b6827f0b8c0f740b1816204f209bc57902d9049e001813e823b047409b4121927e048207fc015251d) (ReplayFast.packedGroup 5 0x944b3896b08ba004200ec02f01fa007c001875b0012117400e8009005e0d0c19f801b003200145b38e5b0062549c46c804b0201005e00b801a803b01b4022401b8036019c08c401b805e04440028b8c803300240178b8b06a207ec001801f14fa01445954011903a1e6440c87ab05c607f400c804f02ca04b409880f101da00e4014400f803e003c1338289003600c45f4808909c60042007c00f23e6030200dc01b223a417c0078267003a0fa487f947d17d212343279116803b00c4892865f21fd006e29980368023001402b80111da20c3400a8369003e003c019804d1d71004602b84e50ece001401380110036007475f806300be027410180c7064a4fb44f889ab014212240a9817507f62f8c016801f015d00b608e81270549009e3b384e502fa015c31b840500a615342ab8e270616007c09e80370a7214cc222813b1ac2007c0308133000a0584013802d20b90186a0e813328e9014e4d9837a80a3115401b404788aa0232015c29500c100a60598738803307e40ed8866800b023429980190e4601bc00c937b0ec21c84391802b008e00140148d610266050a014d28f00324dec0238005018603d200cc073011a014c014812b07ee0064028407380ee01cc00a8019008e01ec60584e680f71b94387801518f101de014812b008e4c743b081e3021500a62f287610ab200a42434073811a014c2f686e311ba01cc22094e3022901ce3b0801911ba1b8c023931d0bda179407c813902b2040c356859b021500ae046802b0776237408980528057023403d80770056179402993bb00e62dec0a0815b017900ae03b8047011a1d8400287230e421b843428029011e0244087802b061e4b6c12180b081230aa4047c7230d0a1d84390937d02be01dc00282ad052e1b7c0878133061e4b6c23593a680f70a2403bc0150e4601be02082ac80a3139c023c687000a148c12787610e3e1b9426f80ff00320024047809700da046201ec28905060cbc04d40359b3214cc1794017800a007c946806f00a2005c055803518921d6c036845d008a00d4055845d00da0cfc1a683431716300401e8c7f15662f642fc93850a5100f601a80ab08ba01b40fc80cb241232243c98a11221249b420e8bd8802f0144037928d003e001400b8047007a092446b845d177a2fb4090833f02de284455981eb0196310a022c1fb0435005e0028017008a0cb40284045800a0112028c01f000a014407d845d00f6014c00f800500a203ec22e928d15ce01bc5838077067e05bc1a28ad515662b2405b93850fcd01de002805101f64a34573806f020a2c1a037c06f05120da4037c01f000a0254037809100ee)) (q (ReplayFast.packedGroup 4 0x2f5c3e7888b06ca01f400d8f250c36324478e804102320014461805b00f23c8c0d98f34800f01c41b48365067e006c3308007003e005c3c2401b800a0c52003c417000d005e004802f02c601b441a80ea800f01c400b808d0a6600540388251007e2f5c0458283011a0a940038f8906ca001418a801b0fa2204400e861d082201040109179004601942cf8087005610140258203020d008630e870503460e84049806d00a9007600d807121fa02ec87b8cab17d1001e87584112286436c6558435000e451200dc07103ad005e00f90fe800b001400580170116006200bc0050016022c144400580360014133801504a2005c00e89cd28c9007600288250076099c00a8049061225dc38083070b02039c3e88885015a0944010826904d63d2a002c0030512005400d89cd003651a4a328289061200542c48283046e0c1c0428f89054a25d40218303058e05241448365000a011c06285351742037200dc01b003a007c0104017864e005a010cbe924e2005a00ec01b060e0c2400e80230069007600d8309002a0bb41ae836506d20c1c01f802317d228044ef8021003a1874040401d80d2017406f9217010601aa00dc2890033099c00140179da2000a008c01f00b1000e9468009000600bc0fd8019003e03f400d819109ca005c00e92ff0006) (q (ReplayFast.packedGroup 3 0xc03a4001803e0a24038800080071b6c00f80670005000600080c0800b000482f40039d7200060018001002a0062001c01f00b2000c002800f055a002c06c803b0b2a00dc4128109026e14cc00940038006000614480150022003c045800700361984020800108aa0d741b48365067e007c004807f005e01140fd80f701ca03aa000c25100e2001c000836928fa122c1738d99092a139c2698f4108263d2a000c00700e2005c00085331e45000603882510116001c00b801b1d4604640028eff0af60da405d81a31e3a295c0008dc90ff23c8476e848b0ca232cc27a853701f2003401e4017800e022c1288071007e) (ReplayFast.packedGroup 0 0xf80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31301 : (runProg 6 (evenMask 217) (s31301,get4 s31301 0) p31301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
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
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h68 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31301 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7119 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4676,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),Z5652,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),(R Z6518 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R Z7268 u82 82),(R u1 Z213 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z4868 u38 38) u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2130,Z5838,Z2130,Z2130⟩,⟨(R u90 Z3006 90),(R Z6715 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4050 u76 76),(R Z7529 u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 Z1268 90),(R Z5040 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2345 u111 111),Z6079,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3195,(R Z6814 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4248,Z7742,(R u79 Z647 79)⟩,⟨Z1490,(R (R Z5277 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2551 49),Z6262,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3342,(R Z6915 u82 82),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7146,(R u65 Z27 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4742 u38 38) u76 76) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1871,(R (R Z5717 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2880,Z6562,Z2880,Z2880⟩⟩,⟨⟨Z275,Z3845,(R Z7296 u94 94),Z275⟩,⟨(R u86 Z1112 86),Z4901,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2159 u44 44),(R Z5958 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3051 127),(R (R Z6737 u68 68) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4104 u76 76),(R Z7563 u88 88),(R u65 Z449 65)⟩,⟨Z1363,Z5099,Z1363,Z1363⟩,⟨Z2384,Z6130,Z2384,Z2384⟩,⟨(R Z3227 u94 94),(R Z6842 u68 68),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z689,Z4452,(R Z7773 u116 116),Z689⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5434 u38 38) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2645 u116 116),(R Z6350 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3417,(R Z6991 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R (R Z7174 u82 82) u88 88),(R u1 Z44 1)⟩,⟨Z960,Z4772,Z960,Z960⟩,⟨Z2006,Z5740,Z2006,Z2006⟩,⟨(R u49 Z2920 49),Z6607,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3875,Z7371,(R u15 Z318 15)⟩,⟨Z1167,(R Z4936 u76 76),Z1167,Z1167⟩,⟨Z2179,(R Z5995 u68 68),Z2179,Z2179⟩,⟨(R u108 Z3100 108),(R (R Z6754 u68 68) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z495 90),Z4158,(R Z7670 u116 116),(R u90 Z495 90)⟩,⟨Z1399,(R (R Z5157 u38 38) u102 102),Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R Z6175 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),(R Z6863 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4519 u38 38) u102 102),Z7814,(R Z720 u94 94)⟩,⟨Z1631,(R (R Z5474 u38 38) u102 102),Z1631,Z1631⟩,⟨(R u113 Z2727 113),(R Z6394 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3462,(R Z7031 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7213 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z978,(R (R Z4829 u38 38) u102 102),Z978,Z978⟩,⟨(R u112 Z2065 112),(R (R Z5802 u38 38) u102 102),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R Z6663 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z359,Z3984,(R Z7491 u88 88),Z359⟩,⟨Z1201,(R Z5005 u76 76),Z1201,Z1201⟩,⟨(R u108 Z2271 108),Z6031,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3152 127),(R Z6789 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,Z4206,(R Z7714 u94 94),Z567⟩,⟨Z1425,Z5219,Z1425,Z1425⟩,⟨(R u113 Z2535 113),(R Z6211 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6890 u94 94),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4602 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1737 u38 38),Z5596,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2781,(R Z6451 u94 94),Z2781,Z2781⟩,⟨Z3522,Z7067,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R (R Z7125 u94 94) u116 116),(R u1 Z8 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4700,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u36 Z1821 36),Z5660,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2841 127),(R Z6530 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R (R Z7275 u82 82) u116 116),(R u65 Z227 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R Z4873 u38 38) u102 102),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2135,Z5862,Z2135,Z2135⟩,⟨(R u90 Z3011 90),(R Z6721 u68 68),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4072 u76 76),(R (R Z7536 u88 88) u116 116),(R u1 Z414 1)⟩,⟨(R u90 Z1318 90),Z5058,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2355,(R Z6090 u116 116),Z2355,Z2355⟩,⟨Z3199,(R Z6822 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4336 u38 38) u102 102),Z7753,(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),(R (R Z5282 u38 38) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6282 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3375,(R (R Z6948 u88 88) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7154,(R u65 Z31 65)⟩,⟨Z935,(R Z4748 u76 76),Z935,Z935⟩,⟨(R Z1896 u38 38),(R (R Z5722 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2884,Z6571,Z2884,Z2884⟩⟩,⟨⟨(R u86 Z285 86),Z3854,(R (R Z7309 u88 88) u94 94),(R u86 Z285 86)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z4909 u76 76),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R u108 Z2166 108),(R (R Z5963 u68 68) u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3062 127),(R Z6741 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,(R Z4118 u76 76),(R Z7578 u94 94),Z459⟩,⟨Z1370,(R (R Z5118 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2393,Z6138,Z2393,Z2393⟩,⟨(R u63 Z3234 63),(R Z6847 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z693,Z4468,(R Z7784 u116 116),Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5447,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R Z6362 u88 88),Z2665,Z2665⟩,⟨Z3433,Z7000,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R Z7184 u82 82),(R u65 Z70 65)⟩,⟨Z965,Z4781,Z965,Z965⟩,⟨Z2022,Z5752,Z2022,Z2022⟩,⟨(R u49 Z2930 49),Z6622,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,Z7379,(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z4965 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2187,(R Z6006 u68 68),Z2187,Z2187⟩,⟨Z3110,(R (R Z6760 u68 68) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R Z507 u76 76),Z4166,(R Z7691 u94 94),(R Z507 u76 76)⟩,⟨Z1403,(R (R Z5162 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u49 Z2518 49),(R Z6186 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z6870 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4542,Z7822,(R u15 Z727 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5479 u38 38) u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2738 113),Z6402,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3467,(R Z7035 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3737,(R (R Z7240 u82 82) u94 94),(R u36 Z150 36)⟩,⟨Z982,(R (R Z4840 u38 38) u102 102),Z982,Z982⟩,⟨Z2083,(R (R Z5808 u38 38) u102 102),Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z6690 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z372,Z4006,(R Z7510 u88 88),Z372⟩,⟨(R Z1206 u22 22),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z6794 u68 68) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4218 u38 38) u102 102),(R (R Z7720 u94 94) u116 116),(R Z587 u44 44)⟩,⟨(R u90 Z1435 90),Z5241,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2539 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3297 127),Z6895,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4614 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1762 u100 100),Z5605,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u86 Z2792 86),Z6470,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3542,(R Z7085 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,Z7130,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4724,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1828 36),(R (R Z5674 u38 38) u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2850 127),Z6539,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,(R Z7282 u82 82),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),Z4883,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2143,(R Z5899 u88 88),Z2143,Z2143⟩,⟨(R u63 Z3023 63),(R Z6725 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4080 u76 76),(R (R Z7549 u88 88) u116 116),(R u1 Z424 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5066,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6102 u82 82),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3209,(R (R Z6832 u68 68) u94 94),Z3209,Z3209⟩⟩,⟨⟨Z671,Z4364,(R Z7763 u116 116),Z671⟩,⟨Z1499,Z5287,Z1499,Z1499⟩,⟨(R u49 Z2597 49),(R Z6294 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3382,(R (R Z6956 u88 88) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7160 u116 116),(R u1 Z36 1)⟩,⟨Z940,Z4755,Z940,Z940⟩,⟨(R Z1920 u102 102),Z5726,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2906 u116 116),Z6586,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z300,Z3861,(R Z7319 u88 88),Z300⟩,⟨Z1130,(R Z4920 u76 76),Z1130,Z1130⟩,⟨Z2171,(R (R Z5975 u68 68) u88 88),Z2171,Z2171⟩,⟨Z3073,(R Z6746 u68 68),Z3073,Z3073⟩⟩,⟨⟨Z474,Z4140,Z7643,Z474⟩,⟨Z1381,Z5131,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6153,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6852 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z704,Z4484,Z7793,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5455 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,(R Z6371 u88 88),Z2700,Z2700⟩,⟨Z3439,(R Z7013 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R (R Z7203 u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z970,Z4802,Z970,Z970⟩,⟨(R Z2028 u111 111),(R (R Z5793 u38 38) u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2946 113),Z6637,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,(R Z7395 u116 116),(R u79 Z341 79)⟩,⟨Z1187,(R Z4984 u76 76),Z1187,Z1187⟩,⟨(R Z2214 u44 44),(R Z6015 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,(R (R Z6765 u68 68) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z530 15),Z4178,(R Z7699 u94 94),(R u15 Z530 15)⟩,⟨Z1413,Z5167,Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z6195 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4550,(R Z7837 u116 116),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5493,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z6418,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3493,(R Z7045 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3745,(R Z7248 u82 82),(R u36 Z161 36)⟩,⟨Z986,(R (R Z4850 u38 38) u102 102),Z986,Z986⟩,⟨Z2105,(R (R Z5815 u38 38) u102 102),Z2105,Z2105⟩,⟨(R Z2991 u26 26),Z6697,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z378,Z4020,(R (R Z7520 u88 88) u94 94),Z378⟩,⟨Z1248,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1248,Z1248⟩,⟨Z2326,(R Z6058 u94 94),Z2326,Z2326⟩,⟨Z3175,(R (R Z6798 u68 68) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z591 u44 44),Z4224,(R (R Z7731 u94 94) u116 116),(R Z591 u44 44)⟩,⟨Z1452,Z5251,Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z6234,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4628,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u36 Z1773 36),(R (R Z5618 u38 38) u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2806,(R Z6494 u94 94),Z2806,Z2806⟩,⟨Z3555,(R Z7091 u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z7136,(R u65 Z23 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4736 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u36 Z1837 36),(R (R Z5679 u38 38) u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2860,Z6554,Z2860,Z2860⟩⟩,⟨⟨Z249,Z3830,(R (R Z7290 u82 82) u116 116),Z249⟩,⟨(R u86 Z1053 86),Z4889,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2153,Z5947,Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7555 u88 88),(R u65 Z440 65)⟩,⟨Z1341,Z5091,Z1341,Z1341⟩,⟨(R u112 Z2377 112),(R Z6114 u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3217,(R (R Z6838 u68 68) u94 94),Z3217,Z3217⟩⟩,⟨⟨Z682,Z4428,(R Z7767 u116 116),Z682⟩,⟨Z1516,Z5300,Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6318,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R Z6982 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3660,Z7168,(R u1 Z40 1)⟩,⟨Z950,Z4761,Z950,Z950⟩,⟨Z1990,Z5735,Z1990,Z1990⟩,⟨(R (R Z2910 u88 88) u116 116),Z6594,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,(R (R Z7350 u94 94) u116 116),(R u15 Z309 15)⟩,⟨Z1142,(R Z4926 u76 76),Z1142,Z1142⟩,⟨(R u108 Z2175 108),(R (R Z5987 u68 68) u94 94),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3094 u44 44),(R (R (R Z6750 u68 68) u82 82) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4153 u38 38) u102 102),Z7653,(R Z484 u26 26)⟩,⟨Z1390,Z5140,Z1390,Z1390⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6162,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨(R u63 Z3247 63),(R Z6857 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z712,Z4508,(R Z7805 u116 116),Z712⟩,⟨Z1620,Z5461,Z1620,Z1620⟩,⟨(R u49 Z2707 49),(R Z6386 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3454,Z7023,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R (R Z7208 u82 82) u88 88),(R u1 Z104 1)⟩,⟨Z974,Z4810,Z974,Z974⟩,⟨(R u36 Z2037 36),(R (R Z5797 u38 38) u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2955 113),Z6647,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,(R Z3974 u76 76),Z7444,Z349⟩,⟨Z1191,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1191,Z1191⟩,⟨(R u108 Z2223 108),(R Z6023 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3128 63),(R (R Z6776 u68 68) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4194,(R Z7708 u94 94),(R u79 Z555 79)⟩,⟨(R Z1418 u26 26),Z5210,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2531 113),(R Z6203 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4594 u38 38) u102 102),(R Z7849 u116 116),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5508,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6434,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3500,(R Z7051 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3756,(R Z7255 u82 82),(R u1 Z200 1)⟩,⟨Z990,Z4854,Z990,Z990⟩,⟨Z2110,Z5823,Z2110,Z2110⟩,⟨(R u90 Z2998 90),(R Z6706 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4040,(R Z7524 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1262 90),(R Z5030 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2341,Z6067,Z2341,Z2341⟩,⟨Z3186,(R (R (R Z6803 u68 68) u88 88) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z634 15),Z4236,Z7737,(R u15 Z634 15)⟩,⟨Z1468,Z5261,Z1468,Z1468⟩,⟨(R u49 Z2547 49),(R Z6250 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z6910 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z763 15),Z4644,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,(R (R Z5624 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u63 Z2815 63),(R Z6503 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3561,Z7103,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,(R Z7120 u94 94),(R u1 Z5 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4684,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1814 u100 100),(R (R Z5654 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),(R (R Z6522 u94 94) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R Z7270 u82 82),(R u65 Z221 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R Z4869 u38 38) u102 102),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2131,Z5845,Z2131,Z2131⟩,⟨(R u90 Z3007 90),(R (R Z6717 u68 68) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z4052 u76 76),(R Z7530 u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1271 90),(R Z5042 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2347 u111 111),Z6085,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3196,(R (R Z6815 u68 68) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),Z4252,Z7744,(R u79 Z648 79)⟩,⟨Z1491,(R (R Z5278 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2572 113),Z6266,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3345,(R Z6916 u82 82),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7148,(R u65 Z28 65)⟩,⟨Z917,(R Z4743 u76 76),Z917,Z917⟩,⟨(R Z1892 u38 38),(R (R Z5718 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2881,Z6563,Z2881,Z2881⟩⟩,⟨⟨(R u86 Z276 86),Z3847,Z7299,(R u86 Z276 86)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z4902,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u108 Z2163 108),(R Z5959 u68 68),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3056 127),(R Z6738 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4112 u76 76),(R (R Z7564 u88 88) u116 116),(R u65 Z450 65)⟩,⟨Z1364,Z5101,Z1364,Z1364⟩,⟨(R u112 Z2386 112),Z6131,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3228 u94 94),(R Z6844 u68 68),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z690,Z4462,(R Z7779 u116 116),Z690⟩,⟨Z1553,Z5440,Z1553,Z1553⟩,⟨(R u36 Z2653 36),(R Z6354 u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3418,Z6992,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R Z7176 u82 82),(R u1 Z45 1)⟩,⟨Z961,Z4773,Z961,Z961⟩,⟨Z2009,Z5742,Z2009,Z2009⟩,⟨(R u49 Z2921 49),Z6615,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3876,Z7373,(R u15 Z320 15)⟩,⟨Z1168,(R Z4955 u76 76),Z1168,Z1168⟩,⟨Z2180,(R Z5998 u68 68),Z2180,Z2180⟩,⟨Z3101,(R (R Z6755 u68 68) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u90 Z502 90),Z4160,(R Z7688 u94 94),(R u90 Z502 90)⟩,⟨Z1400,(R (R Z5158 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u49 Z2511 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R Z6865 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4520 u38 38) u102 102),(R Z7816 u116 116),(R Z721 u94 94)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5475 u38 38) u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2731 113),(R Z6395 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3463,Z7032,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R (R Z7214 u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z979,Z4835,Z979,Z979⟩,⟨Z2066,(R (R Z5804 u38 38) u102 102),Z2066,Z2066⟩,⟨Z2968,Z6666,Z2968,Z2968⟩⟩,⟨⟨Z365,Z3992,(R (R Z7498 u88 88) u116 116),Z365⟩,⟨Z1202,(R Z5009 u76 76),Z1202,Z1202⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6034 u82 82),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3153 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z576,Z4210,(R (R Z7715 u94 94) u116 116),Z576⟩,⟨Z1429,Z5220,Z1429,Z1429⟩,⟨(R u113 Z2536 113),(R Z6218 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),Z6891,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4604 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5597,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u86 Z2783 86),Z6454,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3524,Z7078,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R Z7126 u94 94),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4704,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1822 36),Z5661,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2846 127),Z6534,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R Z7276 u82 82),(R u65 Z232 65)⟩,⟨Z1023,(R (R Z4874 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2136,Z5872,Z2136,Z2136⟩,⟨Z3012,(R Z6722 u68 68),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z415 1),(R Z4074 u76 76),(R Z7540 u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),Z5061,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2358,(R Z6091 u116 116),Z2358,Z2358⟩,⟨Z3200,(R (R Z6826 u68 68) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4352,Z7755,(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),(R (R Z5283 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2594,(R Z6283 u116 116),Z2594,Z2594⟩,⟨Z3376,(R Z6949 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7155 u116 116),(R u65 Z32 65)⟩,⟨Z936,(R Z4749 u76 76),Z936,Z936⟩,⟨Z1897,(R (R Z5723 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2885,Z6575,Z2885,Z2885⟩⟩,⟨⟨(R u86 Z287 86),Z3858,(R Z7310 u88 88),(R u86 Z287 86)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4910 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2167,(R Z5966 u68 68),Z2167,Z2167⟩,⟨(R u127 Z3063 127),(R Z6742 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z460,Z4122,(R (R Z7585 u94 94) u116 116),Z460⟩,⟨Z1371,Z5126,Z1371,Z1371⟩,⟨(R Z2399 u102 102),Z6139,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3235 63),(R Z6848 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,Z4470,Z7785,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5451,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2666 36),(R Z6363 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3434,Z7003,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3686,(R (R Z7185 u82 82) u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨Z966,Z4782,Z966,Z966⟩,⟨(R Z2024 u111 111),(R (R Z5789 u38 38) u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u49 Z2932 49),Z6623,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R Z7392 u116 116),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z4979 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,(R Z6007 u68 68),Z2189,Z2189⟩,⟨(R u108 Z3113 108),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z512,Z4168,(R Z7693 u94 94),Z512⟩,⟨Z1404,(R (R Z5163 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4544,(R Z7827 u116 116),(R u15 Z728 15)⟩,⟨(R Z1657 u88 88),(R (R Z5480 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),Z6410,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3488,Z7036,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z158,Z3739,(R (R Z7241 u82 82) u94 94),Z158⟩,⟨Z983,Z4843,Z983,Z983⟩,⟨Z2084,(R (R Z5809 u38 38) u102 102),Z2084,Z2084⟩,⟨(R Z2988 u26 26),(R Z6691 u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z375,Z4008,(R (R Z7512 u88 88) u94 94),Z375⟩,⟨(R Z1208 u22 22),(R (R (R Z5022 u38 38) u76 76) u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2300,(R Z6046 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R (R Z6795 u68 68) u88 88) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4219 u38 38) u102 102),(R Z7722 u94 94),(R Z588 u44 44)⟩,⟨Z1438,Z5245,Z1438,Z1438⟩,⟨(R u113 Z2540 113),(R Z6226 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6897,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4616 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1763 u102 102),Z5606,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u86 Z2794 86),(R Z6482 u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3547,(R Z7087 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7131,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4730,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1830 36),(R (R Z5675 u38 38) u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2852 127),Z6543,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R (R Z7287 u82 82) u116 116),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),Z4884,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2144,Z5915,Z2144,Z2144⟩,⟨(R u63 Z3024 63),(R Z6727 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7551 u88 88),(R u1 Z426 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5070,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2371 u48 48),(R Z6103 u82 82),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3211,(R (R Z6833 u68 68) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z676,Z4368,Z7764,Z676⟩,⟨Z1503,Z5293,Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R Z6295 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R Z6958 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,Z7161,(R u1 Z37 1)⟩,⟨Z941,Z4756,Z941,Z941⟩,⟨(R Z1922 u102 102),Z5727,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6587,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z302 15),Z3862,Z7324,(R u15 Z302 15)⟩,⟨Z1132,(R Z4922 u76 76),Z1132,Z1132⟩,⟨Z2172,(R Z5978 u68 68),Z2172,Z2172⟩,⟨Z3082,(R Z6747 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R Z480 u26 26),Z4142,Z7645,(R Z480 u26 26)⟩,⟨Z1382,Z5135,Z1382,Z1382⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6155,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R u63 Z3241 63),(R (R Z6853 u68 68) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z706,Z4496,(R Z7794 u116 116),Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5456,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),(R Z6375 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3446,Z7018,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u1 Z92 1)⟩,⟨Z971,(R (R Z4804 u38 38) u102 102),Z971,Z971⟩,⟨(R Z2029 u111 111),(R (R Z5794 u38 38) u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2947 113),Z6639,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,(R (R Z7400 u88 88) u94 94),(R u79 Z343 79)⟩,⟨Z1188,(R Z4989 u76 76),Z1188,Z1188⟩,⟨(R u108 Z2217 108),(R (R Z6018 u68 68) u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3125 63),(R Z6767 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4182,(R Z7701 u94 94),(R u15 Z531 15)⟩,⟨Z1414,Z5177,Z1414,Z1414⟩,⟨(R u113 Z2528 113),(R Z6198 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z6879 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4551,Z7838,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5496,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z6422,Z2753,Z2753⟩,⟨Z3495,(R Z7046 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3746,(R Z7251 u82 82),Z162⟩,⟨Z987,Z4851,Z987,Z987⟩,⟨Z2107,(R (R Z5816 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2992,Z6698,Z2992,Z2992⟩⟩,⟨⟨Z379,Z4028,(R (R Z7521 u88 88) u94 94),Z379⟩,⟨(R Z1256 u26 26),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2329,Z6062,Z2329,Z2329⟩,⟨Z3177,(R (R Z6799 u68 68) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z618,Z4230,Z7733,Z618⟩,⟨Z1453,Z5255,Z1453,Z1453⟩,⟨(R u49 Z2544 49),(R Z6238 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R Z6901 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z759 15),Z4630,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1785,(R (R Z5619 u38 38) u102 102),Z1785,Z1785⟩,⟨(R u63 Z2808 63),(R Z6498 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3557,(R (R Z7092 u88 88) u116 116),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,Z7139,(R u65 Z24 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4738 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5692,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2871,Z6555,Z2871,Z2871⟩⟩,⟨⟨(R Z268 u22 22),Z3831,(R (R Z7291 u82 82) u116 116),(R Z268 u22 22)⟩,⟨(R u86 Z1057 86),Z4891,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2154,(R Z5954 u68 68),Z2154,Z2154⟩,⟨(R u127 Z3045 127),(R Z6733 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4092 u76 76),(R Z7556 u88 88),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5093 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u112 Z2378 112),(R Z6115 u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3220,(R Z6839 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z683,(R (R Z4434 u38 38) u102 102),Z7768,Z683⟩,⟨(R (R Z1521 u22 22) u26 26),Z5310,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),Z6322,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,(R Z6985 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,Z7169,(R u1 Z41 1)⟩,⟨Z951,Z4765,Z951,Z951⟩,⟨Z1996,Z5736,Z1996,Z1996⟩,⟨(R (R Z2911 u88 88) u116 116),Z6595,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z314 15),Z3868,Z7353,(R u15 Z314 15)⟩,⟨Z1148,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1148,Z1148⟩,⟨(R u108 Z2176 108),(R Z5990 u68 68),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3095 u44 44),(R (R Z6751 u68 68) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4154 u38 38) u102 102),Z7654,(R Z485 u26 26)⟩,⟨Z1392,Z5141,Z1392,Z1392⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6163,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨(R u127 Z3248 127),(R Z6859 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z715,Z4510,Z7807,Z715⟩,⟨Z1628,Z5462,Z1628,Z1628⟩,⟨(R u49 Z2712 49),(R Z6387 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3456,(R Z7024 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z113,Z3718,(R (R Z7209 u82 82) u88 88),Z113⟩,⟨Z975,Z4811,Z975,Z975⟩,⟨Z2040,(R (R Z5799 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z6658,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,(R Z3976 u76 76),(R Z7450 u116 116),Z353⟩,⟨Z1192,(R Z5000 u76 76),Z1192,Z1192⟩,⟨(R u108 Z2224 108),(R Z6026 u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3138 63),(R Z6777 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4196,(R (R Z7709 u94 94) u116 116),(R u79 Z556 79)⟩,⟨(R u90 Z1421 90),Z5211,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2532 113),(R Z6206 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R Z6883 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4596 u38 38) u102 102),(R Z7850 u116 116),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6438 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3510,(R Z7052 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3763,(R Z7256 u82 82),(R u1 Z201 1)⟩,⟨Z995,Z4856,Z995,Z995⟩,⟨Z2116,Z5827,Z2116,Z2116⟩,⟨(R u90 Z3001 90),(R Z6707 u116 116),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z401 u68 68),Z4042,(R Z7525 u88 88),(R Z401 u68 68)⟩,⟨(R u90 Z1264 90),(R Z5031 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2342 u111 111),Z6070,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3188,(R (R Z6804 u68 68) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z643,Z4242,(R Z7738 u116 116),Z643⟩,⟨Z1469,Z5265,Z1469,Z1469⟩,⟨(R u49 Z2548 49),Z6254,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R Z6911 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z764 15),Z4646,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1810,Z5625,Z1810,Z1810⟩,⟨(R u63 Z2820 63),(R Z6506 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3572,Z7109,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R Z7121 u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z792 79),Z4688,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1815 u100 100),Z5655,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),(R Z6526 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,(R Z7272 u82 82),(R u65 Z225 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R Z4870 u38 38) u102 102),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2133,Z5855,Z2133,Z2133⟩,⟨(R u90 Z3009 90),(R Z6719 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z406,(R Z4056 u76 76),(R Z7532 u88 88),Z406⟩,⟨Z1287,(R Z5055 u76 76),Z1287,Z1287⟩,⟨Z2348,Z6086,Z2348,Z2348⟩,⟨Z3197,(R Z6819 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),Z4328,Z7748,(R u79 Z656 79)⟩,⟨Z1492,(R (R Z5279 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2573 113),Z6270,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,Z6928,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7151,(R u65 Z29 65)⟩,⟨Z922,(R Z4745 u76 76),Z922,Z922⟩,⟨(R Z1893 u38 38),(R (R Z5719 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2882,Z6566,Z2882,Z2882⟩⟩,⟨⟨(R u86 Z281 86),Z3848,(R Z7307 u88 88),(R u86 Z281 86)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z4903,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R u108 Z2164 108),(R (R Z5961 u68 68) u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3057 127),(R Z6739 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4114 u76 76),(R (R Z7565 u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1366,Z5115,Z1366,Z1366⟩,⟨(R u112 Z2387 112),Z6134,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3229 u94 94),(R (R Z6845 u68 68) u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z691,Z4464,Z7781,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5443,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2661 36),(R (R Z6358 u88 88) u94 94),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3420,Z6995,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R (R Z7177 u82 82) u94 94),(R u65 Z66 65)⟩,⟨Z963,(R (R Z4775 u38 38) u102 102),Z963,Z963⟩,⟨Z2010,Z5750,Z2010,Z2010⟩,⟨(R u49 Z2926 49),(R Z6618 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z323,Z3878,Z7375,Z323⟩,⟨Z1174,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1174,Z1174⟩,⟨Z2181,(R Z5999 u68 68),Z2181,Z2181⟩,⟨(R u108 Z3107 108),(R (R Z6756 u68 68) u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u90 Z504 90),Z4162,(R Z7689 u94 94),(R u90 Z504 90)⟩,⟨Z1401,(R (R Z5159 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R Z6866 u68 68) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4524,Z7819,(R Z722 u94 94)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5476 u38 38) u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2732 113),(R Z6398 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3464,Z7033,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R (R Z7235 u82 82) u116 116),(R u65 Z130 65)⟩,⟨Z980,Z4836,Z980,Z980⟩,⟨(R u112 Z2076 112),(R (R Z5805 u38 38) u102 102),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2977,Z6667,Z2977,Z2977⟩⟩,⟨⟨Z366,Z4000,(R Z7502 u88 88),Z366⟩,⟨(R Z1203 u22 22),(R Z5010 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6035 u82 82),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3154 127),(R Z6791 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z579,Z4212,(R Z7717 u94 94),Z579⟩,⟨(R u90 Z1431 90),Z5236,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2537 113),(R Z6219 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),Z6893,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4610 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5599 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u86 Z2788 86),Z6455,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3525,(R Z7083 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7127 u94 94),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4706,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1824 36),Z5662,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2847 127),Z6535,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3814,(R Z7279 u82 82),(R u65 Z233 65)⟩,⟨(R Z1044 u22 22),(R (R Z4875 u38 38) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2141,Z5879,Z2141,Z2141⟩,⟨Z3018,(R Z6723 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z421 1),(R Z4076 u76 76),(R Z7545 u88 88),(R u1 Z421 1)⟩,⟨(R u90 Z1330 90),Z5062,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2367,Z6094,Z2367,Z2367⟩,⟨Z3201,(R (R Z6829 u68 68) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4360,(R Z7756 u116 116),(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),(R (R Z5284 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2595 49),Z6286,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3378,(R Z6953 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7157,(R u65 Z34 65)⟩,⟨Z938,(R Z4750 u76 76),Z938,Z938⟩,⟨(R Z1918 u102 102),(R (R Z5724 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2888,Z6578,Z2888,Z2888⟩⟩,⟨⟨(R u86 Z290 86),Z3859,(R Z7312 u88 88),(R u86 Z290 86)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2168,(R Z5970 u68 68),Z2168,Z2168⟩,⟨Z3068,(R Z6744 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z463,Z4124,Z7589,Z463⟩,⟨Z1375,Z5127,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6143,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6849 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,(R (R Z4478 u38 38) u102 102),Z7786,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5452,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2667 36),(R Z6367 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3436,(R Z7006 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z88,Z3697,(R Z7186 u82 82),Z88⟩,⟨Z967,Z4783,Z967,Z967⟩,⟨(R Z2025 u111 111),(R (R Z5790 u38 38) u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2940 113),Z6629,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3882,Z7393,(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z4980 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2211 u44 44),(R Z6013 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3116 108),(R (R Z6762 u68 68) u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4170,(R (R Z7694 u94 94) u116 116),(R u15 Z518 15)⟩,⟨Z1411,(R (R Z5164 u38 38) u102 102),Z1411,Z1411⟩,⟨(R u113 Z2525 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R Z6872 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4546,Z7829,(R u15 Z730 15)⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨(R u113 Z2743 113),Z6411,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3489,(R (R Z7042 u82 82) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3741,(R (R Z7244 u82 82) u94 94),(R u36 Z159 36)⟩,⟨Z984,Z4846,Z984,Z984⟩,⟨Z2095,(R (R Z5810 u38 38) u102 102),Z2095,Z2095⟩,⟨(R Z2989 u26 26),Z6694,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z376,(R (R Z4014 u38 38) u102 102),(R (R Z7518 u88 88) u94 94),Z376⟩,⟨Z1235,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1235,Z1235⟩,⟨Z2318,(R Z6047 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4220 u38 38) u102 102),(R (R Z7727 u94 94) u116 116),(R Z589 u44 44)⟩,⟨(R Z1445 u76 76),Z5247,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2541,(R Z6227 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R Z6898 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4618 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨(R u86 Z2797 86),(R Z6483 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3551,(R Z7088 u88 88),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7133,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1831 36),(R (R Z5677 u38 38) u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2855,Z6546,Z2855,Z2855⟩⟩,⟨⟨Z244,Z3828,(R Z7288 u82 82),Z244⟩,⟨(R u86 Z1051 86),Z4886,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2145,Z5939,Z2145,Z2145⟩,⟨(R u63 Z3025 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7553 u88 88),(R u65 Z434 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5072,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6106,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3214,(R (R Z6835 u68 68) u94 94),Z3214,Z3214⟩⟩,⟨⟨Z677,Z4422,Z7765,Z677⟩,⟨Z1504,Z5295,Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R Z6306 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,Z6972,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,Z7162,(R u1 Z38 1)⟩,⟨Z948,Z4757,Z948,Z948⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6590 u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3863,(R Z7340 u116 116),(R u15 Z305 15)⟩,⟨Z1133,(R Z4924 u76 76),Z1133,Z1133⟩,⟨(R u108 Z2173 108),(R Z5982 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3086,(R (R Z6748 u68 68) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z482 u26 26),Z4144,(R Z7649 u116 116),(R Z482 u26 26)⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z6158 u116 116),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u63 Z3242 63),(R Z6854 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z708,Z4504,(R Z7795 u116 116),Z708⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R u49 Z2705 49),(R Z6378 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3451,(R Z7019 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3706,(R (R Z7205 u82 82) u88 88),(R u1 Z100 1)⟩,⟨Z972,Z4806,Z972,Z972⟩,⟨Z2030,(R (R Z5795 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u113 Z2952 113),(R Z6643 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,(R Z7401 u88 88),(R u79 Z344 79)⟩,⟨Z1189,(R Z4990 u76 76),Z1189,Z1189⟩,⟨(R u108 Z2218 108),(R (R Z6019 u68 68) u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3126 63),(R (R Z6768 u68 68) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4184,(R (R Z7702 u94 94) u116 116),(R u79 Z550 79)⟩,⟨(R Z1415 u26 26),Z5191,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2529 113),(R Z6199 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z6880 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4590 u38 38) u102 102),Z7839,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5506,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,Z6423,Z2764,Z2764⟩,⟨Z3496,(R Z7047 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z194,Z3747,(R Z7253 u82 82),Z194⟩,⟨Z988,Z4852,Z988,Z988⟩,⟨Z2108,Z5817,Z2108,Z2108⟩,⟨(R u90 Z2995 90),(R Z6702 u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z383,Z4032,(R Z7522 u88 88),Z383⟩,⟨(R Z1259 u26 26),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2338,Z6063,Z2338,Z2338⟩,⟨Z3182,(R (R Z6800 u68 68) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),Z4232,Z7734,(R u15 Z621 15)⟩,⟨Z1454,Z5257,Z1454,Z1454⟩,⟨(R u49 Z2545 49),Z6242,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R (R Z6906 u82 82) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),Z4632,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,(R (R Z5622 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u63 Z2811 63),(R Z6499 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3559,(R Z7093 u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7142 u116 116),(R u65 Z25 65)⟩,⟨(R Z887 u22 22),(R Z4739 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5706,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2872,(R Z6558 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3832,(R Z7292 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),Z4892,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2155,(R Z5955 u68 68),Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R (R Z6734 u68 68) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4098 u76 76),(R (R Z7561 u88 88) u116 116),(R u65 Z446 65)⟩,⟨Z1355,Z5094,Z1355,Z1355⟩,⟨Z2380,Z6118,Z2380,Z2380⟩,⟨(R Z3225 u94 94),(R Z6840 u68 68),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z685,(R (R Z4436 u38 38) u102 102),Z7770,Z685⟩,⟨(R (R Z1522 u22 22) u26 26),Z5431,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),Z6334,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R Z6986 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R Z7171 u116 116),(R u1 Z42 1)⟩,⟨Z952,Z4767,Z952,Z952⟩,⟨Z2002,Z5737,Z2002,Z2002⟩,⟨Z2912,Z6598,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),Z3873,(R Z7359 u116 116),(R u15 Z315 15)⟩,⟨Z1153,(R Z4929 u76 76),Z1153,Z1153⟩,⟨(R u108 Z2177 108),(R Z5991 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3096 u44 44),(R (R Z6752 u68 68) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4155 u38 38) u102 102),Z7656,(R u90 Z491 90)⟩,⟨Z1393,Z5145,Z1393,Z1393⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6170 u82 82),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u127 Z3249 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4517 u38 38) u102 102),(R Z7812 u116 116),(R Z718 u94 94)⟩,⟨Z1629,Z5463,Z1629,Z1629⟩,⟨(R u49 Z2713 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3458,Z7025,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R (R Z7211 u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z976,Z4812,Z976,Z976⟩,⟨(R u36 Z2049 36),(R (R Z5800 u38 38) u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2958 113),Z6659,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z354,Z3980,(R Z7458 u116 116),Z354⟩,⟨Z1199,(R Z5001 u76 76),Z1199,Z1199⟩,⟨(R Z2241 u111 111),(R Z6027 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3140 63),(R Z6783 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4202,(R Z7711 u94 94),(R u79 Z557 79)⟩,⟨(R u90 Z1422 90),(R (R Z5213 u38 38) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2533 113),(R Z6207 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R Z6884 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4598 u38 38) u102 102),Z7851,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5589 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6439 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3517,(R Z7054 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3765,(R (R Z7262 u82 82) u116 116),(R u1 Z207 1)⟩,⟨Z996,Z4857,Z996,Z996⟩,⟨Z2122,Z5830,Z2122,Z2122⟩,⟨Z3002,(R Z6713 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4044,(R Z7527 u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u90 Z1265 90),(R Z5035 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2343 u111 111),Z6075,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3192,(R (R Z6805 u68 68) u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z645 79),Z4244,Z7739,(R u79 Z645 79)⟩,⟨Z1470,Z5266,Z1470,Z1470⟩,⟨(R u49 Z2549 49),Z6255,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z6913 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z766 15),Z4648,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1811,Z5636,Z1811,Z1811⟩,⟨(R u63 Z2823 63),(R Z6510 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3575,(R Z7115 u116 116),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R Z7122 u94 94),(R u1 Z7 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4692,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u36 Z1819 36),Z5656,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2840 127),(R Z6527 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R Z7274 u82 82),(R u65 Z226 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z4871 u38 38) u102 102),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2134,Z5861,Z2134,Z2134⟩,⟨(R u90 Z3010 90),(R (R Z6720 u68 68) u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4064 u76 76),(R Z7535 u88 88),(R u1 Z411 1)⟩,⟨(R u90 Z1317 90),(R Z5056 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2354,Z6087,Z2354,Z2354⟩,⟨Z3198,(R Z6820 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4334 u38 38) u102 102),(R Z7751 u116 116),(R u79 Z657 79)⟩,⟨Z1493,(R (R Z5280 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2575 113),Z6278,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R Z6929 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7152,(R u65 Z30 65)⟩,⟨Z934,(R Z4746 u76 76),Z934,Z934⟩,⟨(R Z1894 u38 38),(R (R Z5720 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2883,Z6570,Z2883,Z2883⟩⟩,⟨⟨Z284,Z3849,(R Z7308 u88 88),Z284⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4904 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u108 Z2165 108),(R (R Z5962 u68 68) u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3061 127),(R Z6740 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,(R Z4116 u76 76),(R Z7566 u88 88),Z455⟩,⟨Z1369,Z5116,Z1369,Z1369⟩,⟨(R u112 Z2390 112),Z6135,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3233 63),(R Z6846 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,Z4466,Z7783,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5445 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2664 36),(R Z6361 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3432,(R Z6998 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R Z7180 u82 82),(R u65 Z68 65)⟩,⟨Z964,Z4777,Z964,Z964⟩,⟨Z2016,Z5751,Z2016,Z2016⟩,⟨(R u49 Z2927 49),(R Z6619 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,Z7376,(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z4963 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2182,(R Z6003 u68 68),Z2182,Z2182⟩,⟨(R u108 Z3109 108),(R (R Z6757 u68 68) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u90 Z505 90),Z4164,(R Z7690 u94 94),(R u90 Z505 90)⟩,⟨Z1402,(R (R Z5160 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u49 Z2515 49),(R Z6182 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R Z6868 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4527,(R Z7820 u116 116),(R Z723 u94 94)⟩,⟨(R Z1655 u94 94),(R (R Z5478 u38 38) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2733 113),(R Z6399 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3465,(R Z7034 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3735,(R (R Z7238 u82 82) u94 94),(R Z139 u68 68)⟩,⟨Z981,Z4838,Z981,Z981⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5806 u38 38) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2979,Z6670,Z2979,Z2979⟩⟩,⟨⟨Z369,Z4002,(R (R Z7509 u88 88) u116 116),Z369⟩,⟨(R Z1204 u22 22),(R Z5011 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6038,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3162 127),(R (R Z6793 u68 68) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,(R (R Z4217 u38 38) u102 102),(R Z7719 u94 94),Z586⟩,⟨(R u90 Z1433 90),(R (R Z5238 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2538 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6894,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4612 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5601,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2790,Z6458,Z2790,Z2790⟩,⟨Z3536,(R (R Z7084 u88 88) u94 94),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3598,Z7128,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4722,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1825 36),(R (R Z5673 u38 38) u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2849 127),Z6538,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3817,(R (R Z7280 u82 82) u116 116),(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),Z4878,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2142,Z5891,Z2142,Z2142⟩,⟨(R u63 Z3019 63),(R Z6724 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4078 u76 76),(R Z7548 u88 88),(R u1 Z423 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z5064 u38 38) u102 102),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6095,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3208,(R (R Z6830 u68 68) u94 94),Z3208,Z3208⟩⟩,⟨⟨Z669,Z4362,Z7758,Z669⟩,⟨(R Z1497 u94 94),Z5285,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2596 49),Z6290,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3380,(R Z6955 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7159,Z35⟩,⟨Z939,Z4751,Z939,Z939⟩,⟨(R Z1919 u102 102),Z5725,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2899,Z6579,Z2899,Z2899⟩⟩,⟨⟨(R Z295 u102 102),Z3860,(R (R Z7317 u88 88) u116 116),(R Z295 u102 102)⟩,⟨Z1129,(R Z4913 u76 76),Z1129,Z1129⟩,⟨Z2169,(R (R Z5974 u68 68) u88 88),Z2169,Z2169⟩,⟨Z3071,(R (R Z6745 u68 68) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z472,Z4138,(R (R Z7640 u94 94) u116 116),Z472⟩,⟨Z1376,(R (R Z5129 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6147,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6850 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,(R (R Z4480 u38 38) u102 102),(R Z7791 u116 116),Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5453,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,(R Z6370 u88 88),Z2669,Z2669⟩,⟨Z3437,Z7012,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3701,(R (R Z7202 u82 82) u88 88),(R u1 Z89 1)⟩,⟨Z969,Z4800,Z969,Z969⟩,⟨(R Z2027 u111 111),(R (R Z5791 u38 38) u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2943 113),Z6631,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,Z7394,(R u79 Z340 79)⟩,⟨Z1181,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1181,Z1181⟩,⟨(R Z2212 u44 44),(R Z6014 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3119 u116 116),(R (R Z6763 u68 68) u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4172,(R Z7696 u94 94),(R u15 Z519 15)⟩,⟨Z1412,Z5166,Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R Z6194 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6873 u68 68),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4548,(R Z7831 u116 116),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5491,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),Z6414,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3491,(R Z7043 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3742,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u36 Z160 36)⟩,⟨Z985,Z4848,Z985,Z985⟩,⟨Z2104,(R (R Z5814 u38 38) u102 102),Z2104,Z2104⟩,⟨(R Z2990 u26 26),Z6695,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z377,(R (R Z4016 u38 38) u102 102),(R (R (R Z7519 u88 88) u94 94) u116 116),Z377⟩,⟨Z1247,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1247,Z1247⟩,⟨Z2319,Z6050,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z6797 u68 68) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4222,(R Z7729 u94 94),(R Z590 u44 44)⟩,⟨Z1447,(R (R Z5249 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R Z6230 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6899,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4620 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1770 36),(R (R Z5617 u38 38) u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2800 u102 102),Z6490,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3553,(R Z7089 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7134 u116 116),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1834 36),(R (R Z5678 u38 38) u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2859,Z6547,Z2859,Z2859⟩⟩,⟨⟨Z247,Z3829,(R Z7289 u82 82),Z247⟩,⟨(R u86 Z1052 86),Z4888,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2146,(R Z5943 u116 116),Z2146,Z2146⟩,⟨(R u63 Z3035 63),(R Z6730 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4087 u38 38) u76 76) u102 102),(R (R Z7554 u88 88) u116 116),(R u65 Z437 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5090,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u112 Z2375 112),Z6110,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3215,(R (R (R Z6836 u68 68) u94 94) u116 116),Z3215,Z3215⟩⟩,⟨⟨Z679,Z4426,(R Z7766 u116 116),Z679⟩,⟨Z1510,Z5297,Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6310,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R Z6979 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R Z7167 u116 116),(R u1 Z39 1)⟩,⟨Z949,(R (R Z4759 u38 38) u102 102),Z949,Z949⟩,⟨Z1978,Z5733,Z1978,Z1978⟩,⟨(R Z2909 u88 88),(R Z6591 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,(R Z7349 u94 94),(R u15 Z308 15)⟩,⟨Z1141,(R Z4925 u76 76),Z1141,Z1141⟩,⟨(R u108 Z2174 108),(R (R Z5986 u68 68) u94 94),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3092 u44 44),(R (R Z6749 u68 68) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4146,Z7652,(R Z483 u26 26)⟩,⟨Z1389,(R (R Z5139 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z6159 u116 116),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u63 Z3244 63),(R Z6855 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,Z4506,Z7804,Z710⟩,⟨Z1617,Z5458,Z1617,Z1617⟩,⟨(R u49 Z2706 49),(R Z6379 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,Z7021,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,(R (R Z7207 u82 82) u88 88),(R u1 Z101 1)⟩,⟨Z973,Z4807,Z973,Z973⟩,⟨(R u36 Z2036 36),(R (R Z5796 u38 38) u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2953 113),Z6646,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3962,(R (R Z7408 u88 88) u116 116),(R u79 Z346 79)⟩,⟨Z1190,(R Z4991 u76 76),Z1190,Z1190⟩,⟨(R u108 Z2219 108),(R Z6022 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3127 63),(R Z6775 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4186,(R Z7705 u94 94),(R u79 Z551 79)⟩,⟨(R Z1416 u26 26),Z5192,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2530 113),(R Z6202 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4592 u38 38) u102 102),(R Z7841 u116 116),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5507,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2775 u22 22),Z6426,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3498,(R Z7049 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3749,(R (R Z7254 u82 82) u116 116),(R u1 Z195 1)⟩,⟨Z989,Z4853,Z989,Z989⟩,⟨Z2109,Z5818,Z2109,Z2109⟩,⟨Z2997,(R Z6703 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z394,Z4038,(R Z7523 u88 88),Z394⟩,⟨(R Z1260 u26 26),(R Z5029 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2340,Z6066,Z2340,Z2340⟩,⟨Z3184,(R (R Z6802 u68 68) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),Z4234,Z7735,(R u15 Z622 15)⟩,⟨Z1464,(R (R Z5259 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2546 49),Z6246,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,(R Z6909 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z761 15),Z4640,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,(R (R Z5623 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u63 Z2814 63),(R Z6502 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3560,(R Z7094 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z7144,(R u65 Z26 65)⟩,⟨(R Z888 u26 26),(R Z4740 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5707,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2878,(R Z6559 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3842,(R Z7293 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1075,Z4893,Z1075,Z1075⟩,⟨Z2156,(R Z5957 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R Z6735 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4100 u76 76),(R Z7562 u88 88),(R u65 Z447 65)⟩,⟨Z1362,Z5095,Z1362,Z1362⟩,⟨Z2381,(R Z6126 u94 94),Z2381,Z2381⟩,⟨(R Z3226 u94 94),(R Z6841 u68 68),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z688,Z4450,Z7772,Z688⟩,⟨(R (R Z1525 u22 22) u26 26),Z5432,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2636 113),(R Z6338 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3415,(R (R Z6989 u94 94) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,Z7172,(R u1 Z43 1)⟩,⟨Z953,Z4769,Z953,Z953⟩,⟨Z2004,Z5738,Z2004,Z2004⟩,⟨(R u49 Z2917 49),Z6603,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3874,(R Z7367 u116 116),(R u15 Z317 15)⟩,⟨Z1154,(R Z4935 u76 76),Z1154,Z1154⟩,⟨(R u108 Z2178 108),(R Z5994 u68 68),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3097 u44 44),(R (R (R Z6753 u68 68) u82 82) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z492,(R (R Z4156 u38 38) u102 102),(R Z7657 u116 116),Z492⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R Z6174 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R Z6862 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,(R (R Z4518 u38 38) u102 102),Z7813,Z719⟩,⟨Z1630,(R (R Z5473 u38 38) u102 102),Z1630,Z1630⟩,⟨(R u49 Z2719 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3460,Z7026,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u65 Z127 65)⟩,⟨Z977,Z4827,Z977,Z977⟩,⟨(R u112 Z2064 112),(R (R Z5801 u38 38) u102 102),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2961,(R Z6662 u116 116),Z2961,Z2961⟩⟩,⟨⟨Z356,Z3982,Z7484,Z356⟩,⟨Z1200,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1200,Z1200⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6030,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u127 Z3151 127),(R Z6784 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4204,(R Z7712 u94 94),(R Z562 u76 76)⟩,⟨(R u90 Z1424 90),Z5215,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2534 113),(R Z6210 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z6887 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4600 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z5591,Z1712,Z1712⟩,⟨(R (R Z2779 u22 22) u38 38),Z6442,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3521,Z7064,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3769,(R Z7266 u82 82),(R u1 Z211 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4858,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2128,Z5837,Z2128,Z2128⟩,⟨(R u90 Z3004 90),(R (R Z6714 u68 68) u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z403 u88 88),Z4046,(R (R Z7528 u88 88) u116 116),(R Z403 u88 88)⟩,⟨(R u90 Z1267 90),(R Z5037 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2344 u111 111),Z6078,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3194,(R Z6808 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4247,Z7740,(R u79 Z646 79)⟩,⟨Z1471,Z5267,Z1471,Z1471⟩,⟨(R u49 Z2550 49),Z6258,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R (R Z6914 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z786 79),Z4668,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),Z5637,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2824 63),(R Z6517 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3578,(R Z7118 u94 94),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31301 ok31301)
