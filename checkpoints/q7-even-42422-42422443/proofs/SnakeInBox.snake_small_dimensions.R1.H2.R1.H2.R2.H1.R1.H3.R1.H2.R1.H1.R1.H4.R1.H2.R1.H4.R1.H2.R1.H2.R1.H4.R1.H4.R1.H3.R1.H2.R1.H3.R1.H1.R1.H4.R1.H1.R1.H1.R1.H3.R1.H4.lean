import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s39143 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326251) (lf 990883183661121574) (lf 90117)) (node (lf 3691372583) (lf 927847087293972544) (lf 3691372583) (lf 3691372583)) (node (lf 12101532535098123517960) (lf 8264979114614571089974) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577798375) (lf 7748515291257270468616) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3440987) (lf 8117540267814424346674) (lf 5033271307)) (node (lf 1581201) (lf 7084252365015470014480) (lf 1581201) (lf 1581201)) (node (lf 8707854107422429315212) (lf 8265105225299742343240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211051) (lf 8117477196528920117260) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422724115) (lf 878300893047848976) (lf 7969885260326791331908) (lf 3422724115)) (node (lf 101717107957911) (lf 6715425576528734748700) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 105015708942372) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 13153894420) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 1008913530592428078) (lf 9003056058540317540434) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 8043645202929371578414) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778331) (lf 15570108511) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 127550328635428) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597575) (lf 3391803) (lf 7969939287029645459494) (lf 1597575)) (node (lf 3825508361) (lf 918844288233209928) (lf 3825508361) (lf 3825508361)) (node (lf 1044953874296242312) (lf 7527136375461634375738) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66528037642313) (lf 8117540244724680163336) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887580933094851559428) (lf 3309923) (lf 8707746009480191049784) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 783705508053106704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6107619411) (lf 1080976068808933452) (lf 6107619411) (lf 6107619411)) (node (lf 8855513644349823500462) (lf 9003074034455920082956) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691175955) (lf 981891930814890000) (lf 9002956971651933814852) (lf 3691175955)) (node (lf 4362543159) (lf 7527109337371195686940) (lf 4362543159) (lf 4362543159)) (node (lf 8120967257) (lf 11140849702) (lf 8120967257) (lf 8120967257)) (node (lf 8255266875) (lf 16375513108) (lf 8255266875) (lf 8255266875))) (node (node (lf 778273) (lf 963877534721294388) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 1080959576134516782) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764448) (lf 801715503818244104) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227907) (lf 1044943972181000228) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 8560172049193664806954) (lf 4630683653)) (node (lf 11745452171) (lf 1080976071694614604) (lf 11745452171) (lf 11745452171)) (node (lf 129207314768011) (lf 7600959383852160712768) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449960491) (lf 76969840771084) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140973579) (lf 3252619) (lf 9002983986652628320312) (lf 1140973579)) (node (lf 31339638579221) (lf 8264979093723850162192) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973368853) (lf 909832137216704520) (lf 5973368853) (lf 5973368853)) (node (lf 7852679219) (lf 882796790993436692) (lf 7852679219) (lf 7852679219))) (node (node (lf 14564139159) (lf 878307490923020316) (lf 134153707094086) (lf 14564139159)) (node (lf 67624059232299) (lf 8265042150715703230492) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733439131) (lf 12348809272) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248919773) (lf 11140382756) (lf 17248919773) (lf 17248919773))) (node (node (lf 1564823) (lf 963870386754863158) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768226848834) (lf 7527136372163099492404) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892515) (lf 1062924286098178056) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 1044953867785797668) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 107764085456946) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 1080981571400237142) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625468941) (lf 8855401031261475225664) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749317144652) (lf 8117396131735627300876) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1187857) (lf 3506559) (lf 14496235580) (lf 1187857)) (node (lf 64325524299797) (lf 8043699229632225706000) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852302357) (lf 14966423564) (lf 7852302357) (lf 7852302357)) (node (lf 8121131061) (lf 1098976173398310932) (lf 8121131061) (lf 8121131061))) (node (node (lf 10537361555) (lf 107212853674012) (lf 129756465823826) (lf 10537361555)) (node (lf 35738222026781) (lf 1008892086491807772) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321741) (lf 13288333382) (lf 6510321741) (lf 6510321741)) (node (lf 115457138689183988937637950) (lf 972875381952888868) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1843361) (lf 927848738104918074) (lf 1843361) (lf 1843361)) (node (lf 8486430125394151096454) (lf 8043699249423435006004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 7969795155348894924808) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 801731997163995174) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 90119) (lf 3506479) (lf 107763280150566) (lf 90119)) (node (lf 127005875364007) (lf 981890282822516800) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 8043645207327418089526) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 108860778528776) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3277149) (lf 9003056040948131495986) (lf 11476770955)) (node (lf 131954281660560) (lf 8043483056850111528976) (lf 131954281660560) (lf 131954281660560)) (node (lf 12322920488879339945998) (lf 8855419050058031251528) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960495) (lf 118756651761676) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 878304191582781456) (lf 8707773037675025088580) (lf 12013723795)) (node (lf 135802102669463) (lf 7600869292068403839004) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 111063492804644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 1044942872669356052) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280076) (lf 107214061633582) (lf 9003074085033454960744) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 8043681231726390607918) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827035) (lf 16376127604) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 909834881834975268) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3277117) (lf 8707836071577133973542) (lf 1335443)) (node (lf 1333122668064718884) (lf 1008916278633300040) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 99740291233317385855918146) (lf 7527172404258653405242) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132506789404873) (lf 9003056017858387312648) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112709673787531) (lf 3244397) (lf 8117477220718175928376) (lf 112709673787531)) (node (lf 133602945179827) (lf 7896017190651223769104) (lf 133602945179827) (lf 133602945179827)) (node (lf 6107586579) (lf 981902374564741206) (lf 6107586579) (lf 6107586579)) (node (lf 1657386792662171752) (lf 4026826772) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5838921751) (lf 1080971122617221136) (lf 9002983993249698086980) (lf 5838921751)) (node (lf 66524816023605) (lf 837755300651417628) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272279) (lf 12819185706) (lf 15101272279) (lf 15101272279)) (node (lf 2056411) (lf 1098993765584617492) (lf 2056411) (lf 2056411))) (node (node (lf 778255) (lf 1008905279020490804) (lf 778255) (lf 778255)) (node (lf 97926681079912863791333380) (lf 7527091336166825705524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 945830694041583624) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 1062960569982205988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 120957688315946) (lf 13221601413)) (node (lf 15771984011) (lf 963883583041880142) (lf 15771984011) (lf 15771984011)) (node (lf 8634058123378647646346) (lf 8855337980866691924032) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726091) (lf 972854491231846412) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154239495) (lf 3449251) (lf 13153894460) (lf 3154239495)) (node (lf 64325524299827) (lf 7600923328666862616592) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852417093) (lf 990896930509520904) (lf 7852417093) (lf 7852417093)) (node (lf 16443662547) (lf 972868784883023892) (lf 16443662547) (lf 16443662547))) (node (node (lf 14564139145) (lf 918841536836894748) (lf 120959835799626) (lf 14564139145)) (node (lf 94905178124558541550600218) (lf 7896125283639350624284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 778300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754267570396) (lf 1062940778772611108) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 2214830097) (lf 1008906383028650038) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 8265006135112823734324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 91268592222216) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 1062970465587003428) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1140924423) (lf 3457359) (lf 8560181060790966075442) (lf 1140924423)) (node (lf 16040452267) (lf 1080983768276009050) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 981890279936835648) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177963) (lf 9395732492) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035172900632860393480) (lf 105564055560256) (lf 16375513148) (lf 10035172900632860393480)) (node (lf 134152768102578) (lf 8265123208911926280208) (lf 134152768102578) (lf 134152768102578)) (node (lf 12544308438262711091220) (lf 1062972117002059788) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 134706416615604) (lf 972878680487821332) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12550627475) (lf 878301994572759086) (lf 129756868477016) (lf 12550627475)) (node (lf 1423171021246464028) (lf 7379508373079091216430) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 12839366271999406604316) (lf 1044946177043005514) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105567) (lf 101159096746020) (lf 2105567) (lf 2105567))) (node (node (lf 1335331) (lf 981891933633462330) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 8265069185507607035956) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 828737102253850632) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 8117369124431514189862) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 9002893904764476096550) (lf 1106053)) (node (lf 1035927981061849222) (lf 1008911876090257472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 7527172402059630149686) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 120955406614536) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3440993) (lf 1062950674377441336) (lf 11476885643)) (node (lf 63225878454323) (lf 7084333429808762830864) (lf 63225878454323) (lf 63225878454323)) (node (lf 131405532717199) (lf 1080973869785677896) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 134149814779916) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161436819) (lf 878307490117713936) (lf 120959433146436) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 8855247889082935050268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1826852) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 1062958370958917652) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990879889489084556) (lf 878304193998700596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 8265060175009817395246) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695256) (lf 1062977068226936936) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105537) (lf 990899676335603748) (lf 2105537) (lf 2105537)))) (node (node (node (lf 872488965) (lf 3408193) (lf 801734196187250730) (lf 872488965)) (node (lf 1400875) (lf 109964249989192) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 7600977394952135344186) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461640) (lf 882782497342128140) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10537279629) (lf 3285391) (lf 127555697705016) (lf 10537279629)) (node (lf 6863008549520194945170) (lf 810727105817378832) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089990970954113218) (lf 1080987063925211232) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 132507192107241) (lf 115454224138260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1761431) (lf 878297595318222876) (lf 8707908145663846449220) (lf 1761431)) (node (lf 12416639157) (lf 8043645193033766928412) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1044940128319766570) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 1044956066809085972) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319055) (lf 98966986227764) (lf 1319055) (lf 1319055)) (node (lf 1026932878649893058) (lf 819754096281436212) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 801715503818375176) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 15570108452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 828760191998033970) (lf 4765048839)) (node (lf 1941645) (lf 1008919579315667022) (lf 1941645) (lf 1941645)) (node (lf 59928551710789) (lf 8043699256020504772672) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250187) (lf 7231871351402665394188) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3187075) (lf 1062957271447273532) (lf 11745239183)) (node (lf 33538930286629) (lf 8855301925681393827856) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852499033) (lf 105012755857420) (lf 7852499033) (lf 7852499033)) (node (lf 16846315731) (lf 11408850964) (lf 16846315731) (lf 16846315731))) (node (node (lf 118759605059720) (lf 963877533110681628) (lf 8117513259410799607882) (lf 118759605059720)) (node (lf 138001260109979) (lf 918820093944234012) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 13154902084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 11408850980) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 100066497855542) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 7600959377255090946100) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 8707610875103090622472) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 1099008059235991588) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9731907719) (lf 3424597) (lf 8560199075189475590194) (lf 9731907719)) (node (lf 96218744414351) (lf 1080987068958376032) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 7600977402648716738632) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 1098955282677465100) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1224996691971768328) (lf 119859854393379) (lf 990910671452045372) (lf 1224996691971768328)) (node (lf 16376070325) (lf 1008885489422041104) (lf 16376070325) (lf 16376070325)) (node (lf 103367511432038939215151174) (lf 107764957872148) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 107756703416340) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 878307492130979886) (lf 134155183489116) (lf 14698373275)) (node (lf 516151) (lf 8855247898978539700270) (lf 516151) (lf 516151)) (node (lf 121510733389981) (lf 14093639762) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056415) (lf 972878680487821348) (lf 2056415) (lf 2056415))) (node (node (lf 417827) (lf 1080971125435793466) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 963869284357554228) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 9002839845076273135624) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 7231952430489609371686) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 120957419880486) (lf 1597573)) (node (lf 7046750245) (lf 105561169854499) (lf 7046750245) (lf 7046750245)) (node (lf 972888033719779464) (lf 918834387595395126) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121032807) (lf 7969939270536971042824) (lf 8121032807) (lf 8121032807))) (node (node (lf 15944059559947) (lf 3539297) (lf 7748515317645549535288) (lf 15944059559947)) (node (lf 63225878437907) (lf 7895990169053459496976) (lf 63225878437907) (lf 63225878437907)) (node (lf 1071978770998050958) (lf 963882478497087564) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 8560262104693537964044) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946329093) (lf 927831143100301328) (lf 7969939303522319876164) (lf 1946329093)) (node (lf 1515577) (lf 7527091322972686172188) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 129755190755364) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 14496235540) (lf 2056315) (lf 2056315))) (node (node (lf 120957017759884) (lf 918833290969448500) (lf 120957017759884) (lf 120957017759884)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 12987084341976450662432) (lf 6124949611188743929864) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3162371) (lf 13288128548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1044928579018129450) (lf 1409392645)) (node (lf 10994736881380318601250) (lf 981896879892283468) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410282221707) (lf 918836586618650682) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925227) (lf 1062926485121302540) (lf 1925227) (lf 1925227))) (node (node (lf 13758472325) (lf 3482023) (lf 8117513249515194957880) (lf 13758472325)) (node (lf 8929061901273685835922) (lf 819734305072136208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206034056095482002) (lf 860285394489851912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952553) (lf 129749620129812) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429642887) (lf 878301993364799516) (lf 115462009143366) (lf 14429642887)) (node (lf 1531963) (lf 7527172387765978988572) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 12819251250) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846332125) (lf 765703198936973348) (lf 16846332125) (lf 16846332125))) (node (node (lf 1269903) (lf 878307492667850806) (lf 1269903) (lf 1269903)) (node (lf 1026932878448541828) (lf 8264979113515059462196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876131) (lf 945830694041714696) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 990907372917112868) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 11945869362) (lf 13355786375)) (node (lf 61026049810471) (lf 113262784872526) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710733) (lf 8265069192104676802624) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 7231925394598193938444) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3383707) (lf 990902974870536252) (lf 11745222791)) (node (lf 64325255864357) (lf 8043681215233716191248) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852466197) (lf 882810539720867852) (lf 7852466197) (lf 7852466197)) (node (lf 2007157) (lf 945853783786012692) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 1008913529384468508) (lf 9003074068540780544074) (lf 3959660571)) (node (lf 1126004372998078618) (lf 8043744272225569259548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555816989) (lf 1044942878508122180) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 97860561813540) (lf 1007735) (lf 1007735))) (node (node (lf 12953329821) (lf 900827140340645946) (lf 12953329821) (lf 12953329821)) (node (lf 127007486173319) (lf 8855337974269622157364) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047258149) (lf 8560054936911655288840) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 93469628776486) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13490069641) (lf 3490135) (lf 127555295051826) (lf 13490069641)) (node (lf 1433745) (lf 6420169578360718196752) (lf 1433745) (lf 1433745)) (node (lf 1062970472097464516) (lf 8855355999663247949896) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177933) (lf 8560172032700990390284) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 878287698908119056) (lf 1098999263142838332) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 7527055294175667142684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 1826836) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 120952453562388) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537319477269) (lf 963877534318641198) (lf 8117540285406610391122) (lf 33537319477269)) (node (lf 1564855) (lf 7084387489496965791790) (lf 1564855) (lf 1564855)) (node (lf 15101304989) (lf 14765514844) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 107756703416356) (lf 1958111) (lf 1958111))) (node (node (lf 3557072901) (lf 918839882200645667) (lf 3557072901) (lf 3557072901)) (node (lf 57729259970569) (lf 1008905280631341108) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1044909887320457224) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 9002839861568947552294) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 1044926379994873894) (lf 155653)) (node (lf 30239724199943) (lf 927848738507571264) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502125765) (lf 837769594302578742) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 7969876220142187741192) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033517067) (lf 3473755) (lf 9002983983354093436978) (lf 5033517067)) (node (lf 1974465) (lf 7379400270195359711248) (lf 1974465) (lf 1974465)) (node (lf 1062970472097415308) (lf 8855401035659521736776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211047) (lf 8707773006888699510796) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570207763) (lf 819744752043212816) (lf 111063828348996) (lf 5570207763)) (node (lf 135802102669491) (lf 7084360458003596869660) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 12818284580) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 945863679390810132) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 51131384569869) (lf 1080959579020197934) (lf 9003002018643323879512) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 8265006131814288850990) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778327) (lf 15839256684) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 129749620326436) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204363) (lf 3506491) (lf 9002956955159259398182) (lf 1204363)) (node (lf 7046897701) (lf 927851487487967304) (lf 7046897701) (lf 7046897701)) (node (lf 1663051) (lf 8265006138411358617658) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 8560262102494514708488) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 9002893914660080746552) (lf 9887797105876965343236)) (node (lf 92487031319406406267060242) (lf 7084360451406527102992) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 7718232147) (lf 8265123242996786741326) (lf 7718232147) (lf 7718232147)) (node (lf 1974385) (lf 91262015537172) (lf 1974385) (lf 1974385))) (node (node (lf 5838659603) (lf 1008895936393117712) (lf 8117540277710028996676) (lf 5838659603)) (node (lf 66524816023607) (lf 7896044218846057807900) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 882810541734133802) (lf 8120901705) (lf 8120901705)) (node (lf 8255135803) (lf 972892974139195412) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 981891933230809140) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 6863008549512073887796) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 882780298318872584) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3285391) (lf 13556596772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 8707746001783609655338) (lf 4630814725)) (node (lf 15772016811) (lf 1080976073842098252) (lf 15772016811) (lf 15772016811)) (node (lf 8634058124478226456770) (lf 7896107289032050409536) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266891) (lf 882782497342259212) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140973575) (lf 3375481) (lf 8560280143281303289912) (lf 1140973575)) (node (lf 64325255864371) (lf 837748703581650960) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241804357) (lf 12818907144) (lf 6241804357) (lf 6241804357)) (node (lf 7718199347) (lf 909818389160312852) (lf 7718199347) (lf 7718199347))) (node (node (lf 12416458889) (lf 900809546141335580) (lf 8117513257211776352326) (lf 12416458889)) (node (lf 32439015923739) (lf 8855337961075482624028) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139083) (lf 945860937456959544) (lf 138003542139083) (lf 138003542139083)) (node (lf 16443613405) (lf 945847186716147748) (lf 16443613405) (lf 16443613405))) (node (node (lf 1564815) (lf 963877534855512118) (lf 1564815) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 7600923348458071916596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 1098953083654012936) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 1062968266563715108) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 8707746006181656166450) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 117660831383638) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249052438445024641036) (lf 963875881427320896) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1639371844329750604) (lf 8560117989505461846028) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 9346855575561) (lf 3539327) (lf 14764703804) (lf 9346855575561)) (node (lf 64324987297813) (lf 8043744265628499492880) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262711205956) (lf 990896930777956364) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 13724918087124272316468) (lf 882806686598234132) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537361547) (lf 810743601377476654) (lf 134154512400466) (lf 10537361547)) (node (lf 33539064504349) (lf 1080949680529866780) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321693) (lf 1044943978019749958) (lf 6510321693) (lf 6510321693)) (node (lf 2105595) (lf 990889780730806308) (lf 2105595) (lf 2105595))) (node (node (lf 12953329809) (lf 963872585778118714) (lf 12953329809) (lf 12953329809)) (node (lf 8486466154191170060422) (lf 8265060178308352278580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 8117369107938839773192) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 7231925408891845099558) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 7748515307749944885286) (lf 155655)) (node (lf 819750800901554310) (lf 981891934036115520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 8265006136212335362102) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 111059801817096) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3318163) (lf 12348522552) (lf 13624254603)) (node (lf 1466419) (lf 8264843985735028801552) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339913230) (lf 981894677983346760) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449927727) (lf 120955675049996) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 864770297587589136) (lf 9002920942854914785348) (lf 14161207443)) (node (lf 100617327796375) (lf 7896017197248293535772) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 516132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 1062957271447273492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572230797) (lf 819754099167117364) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 8265042160611307880494) (lf 12953526433) (lf 12953526433)) (node (lf 1827031) (lf 16375513183) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 13153894436) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3326269) (lf 8560280133385698639910) (lf 1597587)) (node (lf 1333122666856742920) (lf 1008916280780783688) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 99739700883462732043010058) (lf 8265042167208377647162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789388489) (lf 76968230027276) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10537246859) (lf 3260781) (lf 115461069619256) (lf 10537246859)) (node (lf 102816485367955) (lf 8043591143241168617488) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953375891) (lf 1008923972329013334) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200723052) (lf 107756703219732) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1237139) (lf 89619862323216) (lf 8560280149878373056580) (lf 1237139)) (node (lf 8120639541) (lf 7379562406379015110684) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 11409285162) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 990910671452045332) (lf 2056379) (lf 2056379))) (node (node (lf 86441664369572614215221262) (lf 1008913530995081268) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125907840344261) (lf 7896026217641687826484) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 972852292208459784) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 14093533220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 107761535877253) (lf 3227975) (lf 127554758180906) (lf 107761535877253)) (node (lf 8633913991695749628042) (lf 981897979403911246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 900825486644019264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 1044912086343516172) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3473785) (lf 972885277557686332) (lf 5301985295)) (node (lf 29140480991253) (lf 7896071233846752313360) (lf 29140480991253) (lf 29140480991253)) (node (lf 5570600981) (lf 1044940126038065160) (lf 5570600981) (lf 5570600981)) (node (lf 16443662515) (lf 1062940778772611092) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165808402568) (lf 927831143905607708) (lf 127556905664586) (lf 101165808402568)) (node (lf 94905178124557991190806554) (lf 8043699236229295472668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191345281055680184474) (lf 1826876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754267504860) (lf 1098969576328445988) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 4362346525) (lf 1008913531129298998) (lf 4362346525) (lf 4362346525)) (node (lf 118211393167559) (lf 8855301945472603127860) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990819) (lf 7969741112153366380552) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 1098999263142838308) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1140924421) (lf 3490127) (lf 111062620389426) (lf 1140924421)) (node (lf 11745419407) (lf 1080983770423492698) (lf 11745419407) (lf 11745419407)) (node (lf 112713566560397) (lf 8855446067257749012544) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 945832893065166860) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1224988445433233416) (lf 112163272884259) (lf 972892974139195452) (lf 1224988445433233416)) (node (lf 134152768102578) (lf 8855419019271705673744) (lf 134152768102578) (lf 134152768102578)) (node (lf 1761367) (lf 12818087956) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 990893079265738772) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 837765199141748782) (lf 134154915053656) (lf 14698111123)) (node (lf 1423172670715232284) (lf 7527082325669036064814) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 123709890977997) (lf 1062960575552520266) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105535) (lf 882806686598234148) (lf 2105535) (lf 2105535))) (node (node (lf 303139) (lf 1008908582051905594) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 927840487338524724) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 101164197019656) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 8560090982201348735014) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 111061815083046) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1008913531800387648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 8265042165009354391606) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3473761) (lf 1098979471933276216) (lf 13624369291)) (node (lf 32439284424723) (lf 7379481334988652527632) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532684431) (lf 8265069198701746569292) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 8117513225325939146764) (lf 16175194319) (lf 16175194319))) (node (node (lf 945853788618670227) (lf 900827137522073616) (lf 127556503011396) (lf 945853788618670227)) (node (lf 9076653869361651925142) (lf 810733702887145500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 115461539381284) (lf 6510288983) (lf 6510288983)) (node (lf 113643491687329514818043960) (lf 13556596756) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 120957017759898) (lf 864790095440904244) (lf 120957017759898) (lf 120957017759898)) (node (lf 565315) (lf 8855355985369596788782) (lf 565315) (lf 565315)) (node (lf 12986944728738600517664) (lf 1099008064269221996) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17248952545) (lf 1044942872669356068) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 101166478721066) (lf 1409359877)) (node (lf 32438747488267) (lf 927853686511222860) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410416455883) (lf 7896125300132025040954) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108541542600) (lf 909804095509004300) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479126669) (lf 3375473) (lf 129754720993336) (lf 112710479126669)) (node (lf 8929061901273753084066) (lf 7084369458605781860368) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 981902380672499858) (lf 105012487421960) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194349) (lf 118753161674772) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159251) (lf 810737553593761820) (lf 9003056050843736145988) (lf 12282159251)) (node (lf 12953526455) (lf 8265006121918684200988) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278219) (lf 1062954526829281322) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 1098999263142838292) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564833) (lf 107214464286772) (lf 1564833) (lf 1564833)) (node (lf 918844288368394372) (lf 7084387492795500675124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925349) (lf 828737101985251336) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 15838576676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 101167015591986) (lf 9597689991)) (node (lf 15839084684) (lf 1080977171206242382) (lf 15839084684) (lf 15839084684)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 91268860657676) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3219847) (lf 1098986069003108412) (lf 13892722831)) (node (lf 33538930286613) (lf 864770301345923088) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241853461) (lf 105012755988492) (lf 6241853461) (lf 6241853461)) (node (lf 16846315699) (lf 882803388063301652) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878685320429704) (lf 981874339434151964) (lf 8707809069770579001418) (lf 972878685320429704)) (node (lf 138001260044443) (lf 7896134290838605381660) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810525) (lf 13154115652) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 972870983906312228) (lf 1056887) (lf 1056887))) (node (node (lf 6510092321) (lf 864793393975787578) (lf 6510092321) (lf 6510092321)) (node (lf 118210990497927) (lf 7896107282434980642868) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 9002758780282980319240) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 6567806593440074252326) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13490004103) (lf 3359063) (lf 115460666966066) (lf 13490004103)) (node (lf 131403384971431) (lf 123156242038880) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 7896125307828606435400) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177957) (lf 7453367388276404027404) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 123158389325859) (lf 1044953867785797692) (lf 9731956877)) (node (lf 1499191) (lf 1080943083460100112) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 111063492804628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896951) (lf 491540) (lf 7986896951) (lf 7986896951))) (node (node (lf 8043618171440365453450) (lf 918829992434565166) (lf 129757942218856) (lf 8043618171440365453450)) (node (lf 516143) (lf 810743598491795502) (lf 516143) (lf 516143)) (node (lf 14832853149) (lf 14966997074) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 1044936275599491108) (lf 2056383) (lf 2056383))) (node (node (lf 1368227) (lf 102265521111098) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 8265123228703135580212) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099008067021611204) (lf 9127297032) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3457321) (lf 101166210285606) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 127554489745446) (lf 1138823)) (node (lf 3825524745) (lf 105564055994432) (lf 3825524745) (lf 3825524745)) (node (lf 1044945627757707400) (lf 1008906380142968886) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642341) (lf 8117513223126915891208) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 15944059559941) (lf 3162467) (lf 7969876246530466807864) (lf 15944059559941)) (node (lf 92484965266054652776169490) (lf 8043564121643404345360) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071978770998018190) (lf 8265123241897275113548) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 8560280119092047478796) (lf 16040911055) (lf 16040911055))) (node (node (lf 3557007381) (lf 927848735286345744) (lf 8117513256112264724548) (lf 3557007381)) (node (lf 35737953558581) (lf 8264961085922410414108) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 134153237332004) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255332443) (lf 14764703764) (lf 8255332443) (lf 8255332443))) (node (node (lf 270363) (lf 918841538447507508) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 981880384332185646) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 76974940848136) (lf 141302345474265) (lf 141302345474265)) (node (lf 3187075) (lf 945864778902454308) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 1062942977796046890) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 981896882039767116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129206375243915) (lf 1008908579166224442) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255283307) (lf 1098955282677137420) (lf 8255283307) (lf 8255283307))) (node (node (lf 13758603405) (lf 3506545) (lf 8560235107285029503032) (lf 13758603405)) (node (lf 1482805) (lf 7084387473004291375120) (lf 1482805) (lf 1482805)) (node (lf 6241853523) (lf 105012487749640) (lf 6241853523) (lf 6241853523)) (node (lf 1153054011731837160) (lf 134148203511828) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429905047) (lf 837759151358033948) (lf 118760544075846) (lf 14429905047)) (node (lf 33539064487979) (lf 7600959364060951412764) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 1044940128856637490) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846266589) (lf 801731996492808228) (lf 16846266589) (lf 16846266589))) (node (node (lf 1564827) (lf 918834390481076278) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 8855274923874838855732) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 972852292208590856) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 1044950569250865188) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 990889780730888242) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 981902379597906006) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59929625468997) (lf 8855365002464456196160) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722712141) (lf 7453286323483111211020) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892706439) (lf 3408255) (lf 1062960569982206012) (lf 13892706439)) (node (lf 64325255864341) (lf 8265042144118633463824) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852499013) (lf 1004410478438940684) (lf 7852499013) (lf 7852499013)) (node (lf 8121131123) (lf 972875381952888852) (lf 8121131123) (lf 8121131123))) (node (node (lf 6107144219) (lf 1080953531236483100) (lf 118761349382226) (lf 6107144219)) (node (lf 1126004372998013082) (lf 8265105201110486532124) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869901) (lf 1062957277017636932) (lf 6241869901) (lf 6241869901)) (node (lf 1007727) (lf 882803388063301668) (lf 1007727) (lf 1007727))) (node (node (lf 15100813469) (lf 918836589504331834) (lf 15100813469) (lf 15100813469)) (node (lf 127008023044231) (lf 900818889574252596) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 7305712368694143107080) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 8560054953404329705510) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900799099506311300) (lf 3539287) (lf 134152364916786) (lf 900799099506311300)) (node (lf 1974447) (lf 6641530507245635469328) (lf 1974447) (lf 1974447)) (node (lf 990904631520952460) (lf 918844283200045128) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941733) (lf 8707745985290935238668) (lf 1941733) (lf 1941733))) (node (node (lf 720655664502898824) (lf 783715955024183312) (lf 1099005860212703292) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 8264925057125391384604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 129755190755348) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 127550328635412) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384602653) (lf 981880387217866798) (lf 9002984000946279481426) (lf 51131384602653)) (node (lf 1564847) (lf 8264979110216524578862) (lf 1564847) (lf 1564847)) (node (lf 14832738461) (lf 14764728412) (lf 14832738461) (lf 14832738461)) (node (lf 1958079) (lf 491556) (lf 1958079) (lf 1958079))) (node (node (lf 6778429477) (lf 918839888039215168) (lf 6778429477) (lf 6778429477)) (node (lf 57730333745161) (lf 1080962874669400116) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1098953083654209544) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 882796790993616934) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 286725) (lf 3440943) (lf 1062940778772791334) (lf 286725)) (node (lf 56628540203047) (lf 963875884313002048) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 7379562420672666271798) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 8560172030501967134728) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3490139) (lf 8560280139982768406578) (lf 9597722763)) (node (lf 1974417) (lf 7526974222785304559632) (lf 1974417) (lf 1974417)) (node (lf 1695823) (lf 963880279473832008) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 9002920912068589207564) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422740499) (lf 878301992559493136) (lf 7748542345840383574084) (lf 3422740499)) (node (lf 101717107859607) (lf 7379508363183486566428) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 107764957872164) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 972885277557686292) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127537679366701088780) (lf 1080971124630487086) (lf 8707908156658962727000) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 864786794020339758) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778319) (lf 15838576735) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 134148203708452) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335435) (lf 3178813) (lf 8117540261217354580006) (lf 1335435)) (node (lf 7046733833) (lf 963880284506996808) (lf 7046733833) (lf 7046733833)) (node (lf 50033081294923) (lf 8855301948771138011194) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161865) (lf 8560280116893024223240) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887797112474035109892) (lf 3539303) (lf 108863999754296) (lf 9887797112474035109892)) (node (lf 102816619602099) (lf 7379508356586416799760) (lf 102816619602099) (lf 102816619602099)) (node (lf 5839151123) (lf 1008919574282502222) (lf 5839151123) (lf 5839151123)) (node (lf 62129856946281) (lf 93461307228180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175943) (lf 1008913528579162128) (lf 8560262135479863541828) (lf 3691175943)) (node (lf 8120639543) (lf 8264979100320919928860) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769417) (lf 1004410480452206634) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056435) (lf 990907372917112852) (lf 2056435) (lf 2056435))) (node (node (lf 221199) (lf 1008905279020367907) (lf 221199) (lf 221199)) (node (lf 5167980613) (lf 7084369478396991160372) (lf 5167980613) (lf 5167980613)) (node (lf 1153045214564941984) (lf 909801896485748744) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 972888576092618788) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 115460130095146) (lf 9463472261)) (node (lf 12550758539) (lf 112161125761100) (lf 12550758539) (lf 12550758539)) (node (lf 8043708269824413548682) (lf 8043681241621995257920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 909804095509135372) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3408249) (lf 8707908139066776682552) (lf 3154255887)) (node (lf 33538661834789) (lf 7379562399781945344016) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852499027) (lf 9127583752) (lf 7852499027) (lf 7852499027)) (node (lf 16577896691) (lf 11140382740) (lf 16577896691) (lf 16577896691))) (node (node (lf 14563942537) (lf 900827138327379996) (lf 115462277578826) (lf 14563942537)) (node (lf 67623924949035) (lf 900805695434719260) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733373595) (lf 1044940129259290680) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058959936815324) (lf 972868784883023908) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 8191210140627507527822) (lf 981884785264377910) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217785703672605851654) (lf 7896071253637961613364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 6789149491433807593480) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 1098997064119549988) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 9002893911361545863218) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 1008926174237950042) (lf 11745452199) (lf 11745452199)) (node (lf 12249124504285601153036) (lf 8265123235300205346880) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1639370194860933196) (lf 882782497342455820) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 18143082815497) (lf 107214061027363) (lf 15570108476) (lf 18143082815497)) (node (lf 134702591025331) (lf 8265105194513416765456) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544200349672228290580) (lf 1044940126306500620) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16443662517) (lf 12348489748) (lf 16443662517) (lf 16443662517))) (node (node (lf 12550643867) (lf 878300895061114926) (lf 120960775323736) (lf 12550643867)) (node (lf 35738221977629) (lf 6862999539014284247086) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555702301) (lf 13556768842) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105591) (lf 1044932977064558628) (lf 2105591) (lf 2105591))) (node (node (lf 15100813457) (lf 963877535123947578) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 8855355988668131672116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 8560090965708674318344) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 7453286337776762372134) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 8560172046994641551398) (lf 155659)) (node (lf 1035927981531652258) (lf 1008911876090232867) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595147913) (lf 8855301946572114755638) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 115457848393736) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3375457) (lf 972878680487854136) (lf 11476787339)) (node (lf 32439284441139) (lf 8855139796094808195088) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 8855446071655795523656) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 127552744914956) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 864780748316999696) (lf 115461874925636) (lf 12013756563)) (node (lf 135801968418983) (lf 8043591149838238384156) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 1564708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943320) (lf 1098986069003108372) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121506840682637) (lf 878301994975412276) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559289) (lf 8855337970971087274030) (lf 17248559289) (lf 17248559289)) (node (lf 1827023) (lf 16376389748) (lf 1827023) (lf 1827023)) (node (lf 2105585) (lf 945863679390810148) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 8707908129171172032550) (lf 7158066364012550996100)) (node (lf 1333122668064718856) (lf 1080973874818842696) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 99740291179273090748661770) (lf 8855337977568157040698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080992019110461640) (lf 747674506507747340) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758472331) (lf 3309933) (lf 118759604551736) (lf 13758472331)) (node (lf 102816619585683) (lf 8264952072126085890064) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605092909203) (lf 1008926171352268890) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723048) (lf 111055640756244) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1237127) (lf 107212048367632) (lf 8707854102468317904964) (lf 1237127)) (node (lf 8120705081) (lf 7527136358968959959068) (lf 8120705081) (lf 8120705081)) (node (lf 15101272265) (lf 945860936517435434) (lf 15101272265) (lf 15101272265)) (node (lf 16846315739) (lf 1044953867785797652) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319067) (lf 1080962877555081268) (lf 1319067) (lf 1319067)) (node (lf 112713432342661) (lf 8264961099116549947444) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 1098953083653881864) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 14496235556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3293511) (lf 134151828045866) (lf 1105927)) (node (lf 1400973) (lf 981897981551394894) (lf 1400973) (lf 1400973)) (node (lf 1679437) (lf 7600977398250670227520) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 6789149493632830849036) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3506553) (lf 990899676335603772) (lf 9731956875)) (node (lf 64324987412517) (lf 8043645186436697161744) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852417045) (lf 1062954524547579912) (lf 7852417045) (lf 7852417045)) (node (lf 16577880275) (lf 1098969576328445972) (lf 16577880275) (lf 16577880275))) (node (node (lf 118757994446984) (lf 927848736091652124) (lf 129755928952906) (lf 118757994446984)) (node (lf 102816351084699) (lf 8265060165114212745244) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 127556167467068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 137455329968348) (lf 828755793682972708) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 6509830173) (lf 1080963977066709046) (lf 6509830173) (lf 6509830173)) (node (lf 127007486189767) (lf 864790092555223092) (lf 127007486189767) (lf 127007486189767)) (node (lf 1597603) (lf 8117315064743311228936) (lf 1597603) (lf 1597603)) (node (lf 3326229) (lf 1062977062656868388) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4899086345) (lf 3539279) (lf 7969903264829696196658) (lf 4899086345)) (node (lf 16040452263) (lf 119859854639194) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629963) (lf 1008911877701107776) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175177963) (lf 1044912086343712780) (lf 16175177963) (lf 16175177963))) (node (node (lf 1224996691971784716) (lf 112161125400643) (lf 990907372917112892) (lf 1224996691971784716)) (node (lf 134152768102578) (lf 981863891657768976) (lf 134152768102578) (lf 134152768102578)) (node (lf 48934106587207) (lf 105014769303572) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 1044936275599491092) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 878304193596047406) (lf 127558113624156) (lf 12550627467)) (node (lf 532543) (lf 7896017207143898185774) (lf 532543) (lf 532543)) (node (lf 15101305051) (lf 1098989372571549770) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 12348489764) (lf 2056439) (lf 2056439))) (node (node (lf 319523) (lf 1008913531397734458) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 8265105214304626065460) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 7748461248061741924360) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 8707664934791293583398) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 7969903258232626429990) (lf 1204357)) (node (lf 3825524773) (lf 1080969474624847936) (lf 3825524773) (lf 3825524773)) (node (lf 128107668906121) (lf 8855337975369133785142) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 129751499767816) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624500363) (lf 3490145) (lf 7453367412465659838520) (lf 13624500363)) (node (lf 63225878470707) (lf 7527055287578597376016) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071978770998051014) (lf 8043744298613848326220) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 8707809035685718540300) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004465171) (lf 918823943845543952) (lf 129755526299716) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 120959097602084) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445145505848) (lf 1062960569982205972) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990879889489084556) (lf 878307492533633076) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 581699) (lf 918829989548884014) (lf 581699) (lf 581699)) (node (lf 106390194929471084095537184) (lf 630578715964833800) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952513) (lf 1062957271447273508) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 8560118005998136262698) (lf 2483101701)) (node (lf 58827831894059) (lf 963882481382768716) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509478091) (lf 8265060181606887161914) (lf 129206509478091) (lf 129206509478091)) (node (lf 131957033582792) (lf 9395404812) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13758505101) (lf 3441009) (lf 134152767569976) (lf 13758505101)) (node (lf 8929043885775664726162) (lf 8043600150440423374864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 105012487553032) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194345) (lf 120952453365780) (lf 16175194345) (lf 16175194345))) (node (node (lf 14429642899) (lf 878300893853155356) (lf 9003074065242245660740) (lf 14429642899)) (node (lf 12953526453) (lf 8855301932278463594524) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608357357961290) (lf 1098983323848310826) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846119099) (lf 1062977062656868372) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826977) (lf 837769597188259894) (lf 1826977) (lf 1826977)) (node (lf 8412634141899923931268) (lf 7379535397975390371892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 74770817515528) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 16375513124) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3490121) (lf 8560118010396182773810) (lf 10134560903)) (node (lf 1433647) (lf 1080977173353726030) (lf 1433647) (lf 1433647)) (node (lf 59929625469003) (lf 8855355995265201438784) (lf 59929625469003) (lf 59929625469003)) (node (lf 15772246187) (lf 7969741114352389636108) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3416479) (lf 13288128572) (lf 11745222795)) (node (lf 64325524332597) (lf 7527172381168909221904) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852466245) (lf 860280996711710732) (lf 7852466245) (lf 7852466245)) (node (lf 16309182643) (lf 909824986230177812) (lf 16309182643) (lf 16309182643))) (node (node (lf 118759605141640) (lf 981891931620196380) (lf 8707836091368343273546) (lf 118759605141640)) (node (lf 855786745484361882) (lf 8043708243428550230044) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321755) (lf 14966882372) (lf 6510321755) (lf 6510321755)) (node (lf 1056879) (lf 1044928579017981988) (lf 1056879) (lf 1056879))) (node (node (lf 1319069) (lf 878307492936286266) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 8043681235024925491252) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 765686707470549000) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 6789167522324991524902) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9731907717) (lf 3408215) (lf 118759201898546) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 123158389522528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 8043699260418551283784) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 107761535320076) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731956873) (lf 123156241842243) (lf 1098997064119550012) (lf 9731956873)) (node (lf 30239992635415) (lf 6641611578635998052380) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 1564692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 115454224334868) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 918841538044854318) (lf 134155988795496) (lf 1286173)) (node (lf 1581247) (lf 8264961095818015064110) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 14497079384) (lf 15101305037) (lf 15101305037)) (node (lf 2023663) (lf 1062950674377408548) (lf 2023663) (lf 2023663))) (node (node (lf 1400995) (lf 107214866939962) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 981883682867068980) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 972852292208787464) (lf 1892455) (lf 1892455)) (node (lf 3506473) (lf 7969822193439333613606) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 129753513033766) (lf 1204359)) (node (lf 7046897703) (lf 105561169879104) (lf 7046897703) (lf 7046897703)) (node (lf 8560262138234951729288) (lf 1080963974181027894) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161893) (lf 8560235080896750436360) (lf 7584161893) (lf 7584161893))) (node (node (lf 42332338626565) (lf 3195235) (lf 8117450199120411656248) (lf 42332338626565)) (node (lf 92487031319406406334308386) (lf 8264925050528321617936) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092016033906830) (lf 981896877006602316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 8707854071681992327180) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931262867980292) (lf 963877532305375248) (lf 8560235113882099269700) (lf 10182836931262867980292)) (node (lf 3825655861) (lf 819740902141902876) (lf 3825655861) (lf 3825655861)) (node (lf 66526426882121) (lf 801731999512805414) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255332411) (lf 15570108436) (lf 8255332411) (lf 8255332411))) (node (node (lf 270359) (lf 927848737702264884) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 8855446057362144362542) (lf 1630403) (lf 1630403)) (node (lf 123709890961569) (lf 8559919828922833928200) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195139) (lf 972886377069330468) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 7453367404769078444074) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 1008918477656555596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 129207314800843) (lf 1080966173204283450) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 747674506507878412) (lf 7315742795) (lf 7315742795))) (node (node (lf 7526974222789667537028) (lf 3539313) (lf 9002956965054864048184) (lf 7526974222789667537028)) (node (lf 33538930286643) (lf 7527109330774125920272) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973368901) (lf 882810539452432392) (lf 5973368901) (lf 5973368901)) (node (lf 1990771) (lf 801731996492808212) (lf 1990771) (lf 1990771))) (node (node (lf 12416376969) (lf 878304192388087836) (lf 127556637229126) (lf 12416376969)) (node (lf 67624059232307) (lf 7896107269240841109532) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733439179) (lf 882810542673657912) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248985325) (lf 91263491948580) (lf 17248985325) (lf 17248985325))) (node (node (lf 1826971) (lf 918841538581725238) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 837768494790950964) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 990866690986508296) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 1098993765584617508) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 1044932977064640562) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 1008923975214694486) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132458639373) (lf 927847084408291392) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722662989) (lf 8707664920497642422284) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13892968591) (lf 3441023) (lf 1098989367538040892) (lf 13892968591)) (node (lf 33538661720085) (lf 8855337954478412857360) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241689621) (lf 909832137485139980) (lf 6241689621) (lf 6241689621)) (node (lf 66528306159669) (lf 1044932977064558612) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 6107127827) (lf 1080971123422527516) (lf 120960372670546) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 963856090218020892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869853) (lf 1062972120760156228) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 909824986230177828) (lf 974959) (lf 974959))) (node (node (lf 1319057) (lf 918841538850160698) (lf 1319057) (lf 1319057)) (node (lf 8486466157489772093634) (lf 7600977391653600460852) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693637) (lf 97865662087176) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 8707628905994274553894) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1138699) (lf 3359067) (lf 8117513246216660074546) (lf 1138699)) (node (lf 16174817455) (lf 6715317483540607893520) (lf 16174817455) (lf 16174817455)) (node (lf 1062962225558880396) (lf 8855365006862502707272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941709) (lf 9002893890470824935436) (lf 1941709) (lf 1941709))) (node (node (lf 1204243) (lf 878297594512916496) (lf 7453376426261984362564) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 8855220867485170778140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 105014769303588) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 134148203708436) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 981891932828155950) (lf 8707854110164899299410) (lf 33537050976269)) (node (lf 1581121) (lf 7379562416274619760686) (lf 1581121) (lf 1581121)) (node (lf 1008927827197264028) (lf 14967079004) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 9445859000902036996286) (lf 118753161871396) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10773348927598900822020) (lf 918839882200670272) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532526851584983048) (lf 7084387493895012302902) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 108203214782563847118569510) (lf 7305793433487435923464) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260715) (lf 11140562982) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 1098969576328626214) (lf 548869)) (node (lf 100617059360903) (lf 963877535526600768) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 7527136373262611120182) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 9002893888271801679880) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3539291) (lf 9003001997752602951730) (lf 10403029131)) (node (lf 16174817425) (lf 7895909104260166680592) (lf 16174817425) (lf 16174817425)) (node (lf 12322848423038629232654) (lf 8265123239698251857992) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7584210991) (lf 115458116829196) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 837759150552727568) (lf 8117477227315245695044) (lf 5570453523)) (node (lf 135802102669479) (lf 7527082315773431414812) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 108864469516324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 990899676335603732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280084) (lf 95668451344430) (lf 9003056064037875679324) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 7527172397661583638574) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1843423) (lf 15839518828) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 891820483057057828) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3244349) (lf 8560262118987189125158) (lf 1597579)) (node (lf 7046897673) (lf 981894683016511560) (lf 7046897673) (lf 7046897673)) (node (lf 58829979639883) (lf 864793391090106426) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032777) (lf 8707908112678497615880) (lf 8121032777) (lf 8121032777))) (node (node (lf 9731940491) (lf 3178861) (lf 111063023042616) (lf 9731940491)) (node (lf 100617462112403) (lf 7527082309176361648144) (lf 100617462112403) (lf 100617462112403)) (node (lf 7718264915) (lf 8265123247394833252438) (lf 7718264915) (lf 7718264915)) (node (lf 13577380161132323242088) (lf 97859890610196) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5838659591) (lf 1080953530431176720) (lf 8707836088069808390212) (lf 5838659591)) (node (lf 4362543157) (lf 8855274910680699322396) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509769) (lf 909832139498405930) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056427) (lf 1044950569250865172) (lf 2056427) (lf 2056427))) (node (node (lf 188431) (lf 1008905283517022260) (lf 188431) (lf 188431)) (node (lf 6778626117) (lf 7379517383576880857140) (lf 6778626117) (lf 6778626117)) (node (lf 1153045214564909216) (lf 9126969352) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3318163) (lf 990902974870536228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 118758665027626) (lf 13221568645)) (node (lf 15772115115) (lf 112163273244748) (lf 15772115115) (lf 15772115115)) (node (lf 8634004080183119200394) (lf 8265042170506912530496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 9395535884) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301739535) (lf 3424633) (lf 909834881834975292) (lf 5301739535)) (node (lf 33538661834773) (lf 7527136352371890192400) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241804309) (lf 945860934235734024) (lf 6241804309) (lf 6241804309)) (node (lf 16846332147) (lf 945847186716147732) (lf 16846332147) (lf 16846332147))) (node (node (lf 14564139169) (lf 918823944650850332) (lf 118760812511306) (lf 14564139169)) (node (lf 94905178124558541550665754) (lf 7600977378459460927516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 1564732) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754267570412) (lf 990883183660941348) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1318945) (lf 981891933365026870) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 8043645206227906461748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 747672308961034248) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 1044956066809085988) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3408207) (lf 7748524321546269409330) (lf 1122313)) (node (lf 11745452175) (lf 1008926176385433690) (lf 11745452175) (lf 11745452175)) (node (lf 121509793849541) (lf 8855419045659984740416) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639371844329701452) (lf 909804095509331980) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 10035172900632860393480) (lf 107214866432035) (lf 15838576700) (lf 10035172900632860393480)) (node (lf 12349513906) (lf 963849493148254224) (lf 12349513906) (lf 12349513906)) (node (lf 12544308438262711205908) (lf 1062954524816015372) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16443547829) (lf 945857082320945172) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698127515) (lf 819750800632234030) (lf 127557845188696) (lf 14698127515)) (node (lf 1423172670715281460) (lf 7084360467899201519662) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 6241755165) (lf 14966931530) (lf 6241755165) (lf 6241755165)) (node (lf 2105583) (lf 1098976173398310948) (lf 2105583) (lf 2105583))) (node (node (lf 15101075617) (lf 981886984287633466) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 918833288083767348) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 9002812823478508863496) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 97867675353126) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 8707745999584586399782) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1008911880586788928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906181) (lf 864791192066850870) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 118756383326216) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3408225) (lf 1044936275599523896) (lf 13624270987)) (node (lf 63225610018867) (lf 702640714760290320) (lf 63225610018867) (lf 63225610018867)) (node (lf 113813078204559) (lf 1008916275747618888) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 129751768203276) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 864770297789153296) (lf 118760409858116) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 8264952078723155656732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 778276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 13288128532) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87971467575436) (lf 837768497676632116) (lf 87971467575436) (lf 87971467575436)) (node (lf 1153027620231119008) (lf 900815591039369262) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 1062964973599031378) (lf 1843297) (lf 1843297)) (node (lf 2105569) (lf 972885277557686308) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1089541) (lf 3375425) (lf 9003056034351061729318) (lf 1089541)) (node (lf 1333122668064702472) (lf 109962102505544) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 99740291233316286277107722) (lf 900822188109135930) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957033582820) (lf 76969840640012) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731940485) (lf 3342701) (lf 120958627840056) (lf 9731940485)) (node (lf 133603213631667) (lf 8855247882485865283600) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361344659) (lf 1080983765390327898) (lf 133605361344659) (lf 133605361344659)) (node (lf 1657395039200706664) (lf 294932) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1499287) (lf 783715955829489692) (lf 9003002007648207601732) (lf 1499287)) (node (lf 106115288719541) (lf 7896071240443822080028) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687688) (lf 990896932791222314) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846315707) (lf 1098997064119549972) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319063) (lf 1080971125033140276) (lf 1319063) (lf 1319063)) (node (lf 125907571875973) (lf 8855256909476329340980) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 747672307484622856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 14764703780) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3375433) (lf 8117540263416377835562) (lf 4764803079)) (node (lf 1941675) (lf 1008919577168183374) (lf 1941675) (lf 1941675)) (node (lf 51132458688581) (lf 7896125303430559924288) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943787) (lf 747674507984289804) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3539321) (lf 1044942872669356092) (lf 9731956871)) (node (lf 64324987412501) (lf 8265006115321614434320) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241853509) (lf 1098983321566609416) (lf 6241853509) (lf 6241853509)) (node (lf 16577880243) (lf 93462515236884) (lf 16577880243) (lf 16577880243))) (node (node (lf 118759605141654) (lf 963859940924637212) (lf 134153975529546) (lf 118759605141654)) (node (lf 138001260109995) (lf 8855355975473992138780) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029609626) (lf 1004413780731969604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140753864851676) (lf 93462515236900) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 4362346513) (lf 1080971125167358006) (lf 4362346513) (lf 4362346513)) (node (lf 113812943986823) (lf 7527172400960118521908) (lf 113812943986823) (lf 113812943986823)) (node (lf 8929278100447367282850) (lf 8560036922513145774088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 1099005860212703268) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3391829) (lf 8117477217419641045042) (lf 9740205138888510980100)) (node (lf 16040452239) (lf 1080987066810892384) (lf 16040452239) (lf 16040452239)) (node (lf 121509793849485) (lf 1080969471739166784) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941739) (lf 1062926485121630220) (lf 1941739) (lf 1941739))) (node (node (lf 1224996691971784712) (lf 117660831105059) (lf 1098993765584617532) (lf 1224996691971784712)) (node (lf 16376045746) (lf 8855446040869469945872) (lf 16376045746) (lf 16376045746)) (node (lf 48934106488855) (lf 12818284564) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 1098979471933243412) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 864786796906020910) (lf 129757136912476) (lf 14698111115)) (node (lf 516155) (lf 8264952088618760306734) (lf 516155) (lf 516155)) (node (lf 14832853197) (lf 14094426194) (lf 14832853197) (lf 14832853197)) (node (lf 2056431) (lf 945857082320945188) (lf 2056431) (lf 2056431))) (node (node (lf 352291) (lf 1080966176089964602) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 8855401024664405458996) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 8560117987306438590472) (lf 15906676933) (lf 15906676933)) (node (lf 3375401) (lf 9002812839971183280166) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 118758396592166) (lf 1335429)) (node (lf 2617548809) (lf 1080971125838446656) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874296258756) (lf 900819989085880374) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584161895) (lf 134149546344456) (lf 7584161895) (lf 7584161895))) (node (node (lf 1155085) (lf 3514795) (lf 107764488110136) (lf 1155085)) (node (lf 63225610002451) (lf 7600842263873569800208) (lf 63225610002451) (lf 63225610002451)) (node (lf 999912930287337614) (lf 8265105227498765598796) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 8117540246923703418892) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946329107) (lf 918841536031588368) (lf 134153572876356) (lf 1946329107)) (node (lf 9076653868811560468630) (lf 7379517370382741323804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 127556167467044) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955257345633878072) (lf 14093533204) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120956816408716) (lf 900827139937992756) (lf 120956816408716) (lf 120956816408716)) (node (lf 614467) (lf 927837188803641390) (lf 614467) (lf 614467)) (node (lf 12987084341976450695200) (lf 630578717038575624) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248821441) (lf 1098986069003108388) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 882798990016872490) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 963882483530252364) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113813212455051) (lf 8855355991966666555450) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957033566408) (lf 1044912086343385100) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 10537246853) (lf 3457393) (lf 7969939296925250109496) (lf 10537246853)) (node (lf 8929061900174174208146) (lf 8264961079325340647440) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1089990970752647314) (lf 860280996443275272) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175177961) (lf 127550328438804) (lf 16175177961) (lf 16175177961))) (node (node (lf 12282159239) (lf 819744752848519196) (lf 7748542346939895201862) (lf 12282159239)) (node (lf 105565532897460) (lf 864776898415689756) (lf 105565532897460) (lf 105565532897460)) (node (lf 104575551798932480008470554) (lf 882810542271004722) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846332141) (lf 1099005860212703252) (lf 16846332141) (lf 16846332141))) (node (node (lf 1269911) (lf 864791194952532022) (lf 1269911) (lf 1269911)) (node (lf 1026930679425286276) (lf 7527109350565335220276) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876163) (lf 9127100424) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 972892974139195428) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3539273) (lf 9002839868166017318962) (lf 11208302727)) (node (lf 25841409253391) (lf 113260637388878) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688525) (lf 918839885153534016) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224444023324234301610) (lf 8560036924712169029644) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3359103) (lf 13556596796) (lf 13892706443)) (node (lf 31339638464533) (lf 7896107262643771342864) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973254165) (lf 860285394758287372) (lf 5973254165) (lf 5973254165)) (node (lf 9224480056519836713138) (lf 11945787412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 8707854105766852788298) (lf 1269787)) (node (lf 1126004372998078634) (lf 8265069172313467502620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555817037) (lf 945863686705791044) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056863) (lf 828760191729549348) (lf 1056863) (lf 1056863))) (node (node (lf 10805813393) (lf 900822190994817082) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 8265042163909842763828) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258181) (lf 93467615510536) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 765703200144965670) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13490004101) (lf 3424599) (lf 120958225186866) (lf 13490004101)) (node (lf 1581231) (lf 131954482544752) (lf 1581231) (lf 1581231)) (node (lf 130305886822541) (lf 8265060189303468556360) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974509) (lf 8117450174931155845132) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 734172510832263184) (lf 1044956066809086012) (lf 9731940489)) (node (lf 93694038668630720082395158) (lf 7379481341585722294300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 778260) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 118753161871380) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 927848737299611694) (lf 134156257230956) (lf 15944730714125)) (node (lf 1564859) (lf 8855256906177794457646) (lf 1564859) (lf 1564859)) (node (lf 123709890863261) (lf 14496292952) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023615) (lf 1098979471933243428) (lf 2023615) (lf 2023615))) (node (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 8855446060660679245876) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 990866690986704904) (lf 7047274567) (lf 7047274567)) (node (lf 3522857) (lf 8707691956389057855526) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 134151559610406) (lf 1335431)) (node (lf 7046750217) (lf 107215269593152) (lf 7046750217) (lf 7046750217)) (node (lf 1044953874296258696) (lf 7379562422871689527354) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121032805) (lf 9002956938666584981512) (lf 8121032805) (lf 8121032805))) (node (node (lf 42333143965709) (lf 3228003) (lf 8560172056890246201400) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 8855220860888101011472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 1008918474770874444) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 9003056020057410568204) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 981874338628845584) (lf 8707809066472044118084) (lf 1237015)) (node (lf 66524279136309) (lf 7379535384781250838556) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288969) (lf 12819152934) (lf 6510288969) (lf 6510288969)) (node (lf 8255266907) (lf 15838576660) (lf 8255266907) (lf 8255266907))) (node (node (lf 270351) (lf 963869287243235380) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 1008901982096457774) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 74769206771720) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3219847) (lf 990900775847247908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 107763548586026) (lf 2483200005)) (node (lf 12550791339) (lf 1008918479804039244) (lf 12550791339) (lf 12550791339)) (node (lf 120410416439435) (lf 7527172407557188288576) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 828739301008506892) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3277173) (lf 8560262128882793775160) (lf 1171471)) (node (lf 31339638579237) (lf 8043618164838932889616) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852466259) (lf 891817738707189768) (lf 7852466259) (lf 7852466259)) (node (lf 7852679251) (lf 91263491948564) (lf 7852679251) (lf 7852679251))) (node (node (lf 14563860617) (lf 864780749122306076) (lf 129755660517446) (lf 14563860617)) (node (lf 33539064422427) (lf 8043681221830785957916) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003542139091) (lf 12819300408) (lf 138003542139091) (lf 138003542139091)) (node (lf 17248985309) (lf 882796790993436708) (lf 17248985309) (lf 17248985309))) (node (node (lf 1237135) (lf 927848737836482614) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 7379562419573154644020) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 1044909887320260616) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 990910671452045348) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3293515) (lf 1098976173398392882) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 1008923977362178134) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639371844329750628) (lf 101164465455116) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 14093533244) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 900799098364952592) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852498965) (lf 9396019212) (lf 7852498965) (lf 7852498965)) (node (lf 8121131109) (lf 1062947375842476052) (lf 8121131109) (lf 8121131109))) (node (node (lf 6107389979) (lf 89620667629596) (lf 127557442535506) (lf 6107389979)) (node (lf 35738222026805) (lf 8265123215508996046876) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398229021) (lf 1098986074036666436) (lf 51133398229021) (lf 51133398229021)) (node (lf 909407) (lf 11945787428) (lf 909407) (lf 909407))) (node (node (lf 1581217) (lf 927843788759089210) (lf 1581217) (lf 1581217)) (node (lf 7896134315035445444742) (lf 7896125296833490157620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693605) (lf 7748434226463977652232) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 6789203551122010554406) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885787659) (lf 3391835) (lf 9002956961756329164850) (lf 2885787659)) (node (lf 16174669969) (lf 6862891436130552741904) (lf 16174669969) (lf 16174669969)) (node (lf 1062970472097464460) (lf 927851482454802504) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 111060070252556) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 810737552788455440) (lf 108864805060676) (lf 1543675923)) (node (lf 101717107957927) (lf 783712105122873372) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 105015306240036) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 909834881834975252) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 1008901984982138926) (lf 9003002015344788996178) (lf 51129237020685)) (node (lf 70922862567457) (lf 7527136368864564609070) (lf 70922862567457) (lf 70922862567457)) (node (lf 794719) (lf 15570821224) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 120952453562404) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 918841539252813888) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534344) (lf 7527109351664846848054) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 972868784883204134) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p39143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4042960cefd21de132c86944b5822212d295fc55d0ac632b2735c78d24164a842e74e2f9cd638bc2658e64a57b15fc3c5859524360e1a95dc15b094214da95cca1f06c227d295bc39f0caa173a95ac5bf00420842959c5870a5a07843c785a2877301241dc435986ee0d62958c1ad036e052a957c4b7096204d4295850c900320b440052ada53a4aae0ea81b703254aa695092a4a54f05b41ad52a580ae0842951c5890b1612c2950c60d0c121df294fc23f06ad0a7e0f8829e9c0713042658e02a53b07540a5529b8e560d627dccfb91d62130c75a4fb989ba132c7dc4c3998ae2d441b08c38a4171e34905438f8f220e3a94cc3a109694a5e0978314a52b07cc302820ca5270dd40ef838ea38703141b886870f0e489c3568803a386200a948c0c504c14a3e0eb857b25150d6e1bb835aa51b0ddc395835aa51705940ca4e9d8c7e19148844e838d3a1a642e74e8183de01fc11e45a78f26169a73dce811cf639dc2288e9c9cf73a04741844f1cf53a0e22a8e819d063a0422d8e72a51304c428551af872e19148d79282a25b115c229912ca50f06b40db814ca50b0ddc36386cb06ad4a0e0f780830479210e44588428f97222c3e552818d721ad43be47cd905a1f3244ac78b06c20dbc446889511b2225c40f8837241e462c145831905d51eb630787aca4ff046c0c3527d8a42165224cc58701a6126293dc3750f2e079c1c752798f2e169293bc7910e9549d6343927386e6031412f52718afe1e1c2cb526f8bb600d48f9526d8bb61992935c5df0c7e07bc03f81fd047649a68de87e2a4c71e5c931526784ea023c06e8446a4cb020c11d480d91a22032931c58703ce169a930c1dd24bf034c07d415582aa44542f0917682ab176c2ee911682a305440d78154907f044425c42fb86e20bea3d8c037075201bc3d8883ea42b0db490a525d806e0ea2107c1f300c609b4107525b85fe1eb292cd10f08be3a2292bc08b088949560b381630889494e2c591a5005a05840e25251905e493e46c8802a49b06cc0e180faa49715fc2cb81852493223c3e8c8d50fa1054e0988152a4271bc490952478d5a49168e18864a4871c9c39285cea4831934350523f83e6083a91ec08b088d1eb60f987aca477483488a922b22054836906845308a23a3a906d14d08be39fa809d237247648342289013042e3e8a91dd01d2473085c7d952379bfe38542288e0aa46b0dd41c752338bd218ba918c1a501d948be39485730e9548b60ad853aa45711642288e74a4531a1c35652278d0e080413051b58b1a03748da522581161122911c5730e994886910911508ba3a3a910c45b08c239d290fce8b22de117c888521d8afe074c90a8597243720dc90cc8971129485e1b88321242b074c1c4521386e208043438261034e0bf2908c12f03be0ccc0a9520f8e46057c1a3520da012085c7c5520b8d1e1df2904c58906ee1cd43be52078daa044415a41998d8a1ba20cbc197035a06628fbc5af23ee1992902c5fb00a20f1a901c1dd01f5480604885c10b7e16ec12588d382d200b23f2c7e50f63234c3d851ff861a1df28fec72b0ef947ee45487e6a3f31e6c41e51f7914e234444d41fd83d600ec0fe51f58c7a19828f9c1eb05be07f28f8c63f0cc147be0ea814ea3db0ea433291e5908222a646088a88ff347943fc51eb8e0204ec18951e98c4a19828f3c1eb03f9216642c91e591a220f28f1c01b002601ea8f0c5c90b6a0ee623a83b8a3bf178c17181fca3bb1c0409d850aa3b707340d585950fb2236444647b590b223443da51d980920ed28ebc715102a236446151d58e5215328e9c5870b4d473e1cf91ce8ccf1814182805f0421198e33385a90cc5474631e84550cc9473e32a8095088d47362e786a10d8e1df28dac69f09311d3e2c6869f09390ece1cd83b28e9b1d343b1874e800f001c00091b4a39704bc198814aa393163424c51c7a3420712426c88b1099217e42f87f8a38b1d8435688d72387236445951c191a22162423c39b07711e6e3cd8846a37f09447e1480f8736203a8dec8d10ff146ee3cf885aa3730014000863f047546de09881c4a07b18fc31e903c909317dc1e2481188e60ee23d1c7a310211e7e3cf8848a36b18f421651b3849a3d428d8c39b076d46be21687a78f4e1ffa8d6c6652357216442fc8d1114d203e2f883b88f4f1e9c42f47fb901e23043fd51a981e2469e44987c391721f0a8d2c135027200b28d1c137026600b28d0c12d025600b28cfc72902ce15328cec0c501dd1eb60318210870f0db41c347ab8d0e1e1c2c080c503a2165c44688930f5a1eac43e87c3116e14ec07684590d55466e046826704954666193832b063a303a854c1af036e065284ad095213a114c854509588ae117484a519182c6059c224505188be431a161c1b10372065215fcf570586414215ed191057e0af41688f5e857f416415f8f7a85870b0c7c282bf20bd465e3b58763048a0d6a7abcf5705aa0af41688f66a32b28ec8c9c4a1146d415e3b5876302ca0d62161c2c305b23d62828d0511eaf415c16482df1ead415e7bb82c520ad41467b49051059a424a8c8d0531eda0b14845518f80b6017c0e24ca99952148428b8ca6995332b42898ca8a31b01248c64d95a31e365401880351c5536568c78d9f007636528c7c033007200fc6cb518d88d60ee28c5c1d30709) (ReplayFast.packedGroup 6 0x4c3a957c0ed0d564aa63e388bca53f1a4c24d52978bce4b32948c6930d7549f61e5850ca4f3031c077526782221b5415b5265815e4c12735c1f31cd549761d092aea3b715fc8ed51ed872647b23d5c5570f55492e37792f0a45b148496b522186f24a5a90fc1f3255148760e6924a8f630e4c3d85217873e499a909c3252425482e29092d8a04707cc81151f3a5fe4b2a8efc581257546be3c1927ca3170db490e512da442487a471c58925e923862c092e891bf116489648dd8e4e482a46dc083235d23661b9929091ab0dec94f48d18b0e49e2464c39324b923063229264917f16049164849872a212245cc03f23bd225e2f191f291171e2c90b429b83e20a6a1c4c36d0711097e1b9825e847307bc11c423d83de08f211dc1ef047510c61cb8430910b073c8ce45978afe165a1e0c39507810f1e1ca83c685fb0dc417e426186e6098212dc37304b510b61cb842c85f30dc417c42f786e20bda131c37304c509761b9825c846f07bc11b42a383e20a8a150c1f105410a760f8829c90770db48c5438586da0e121c1c36d07050e061b6838087530e4c1d443c3872a0f0a1e2c39507890f261ca83c88a6f160429b453b8b0214ea244c585091114d62c085348fb720ec3ed4839907620e240ec83b1039202e41d880a8fef20ec3fb47c790761f1a0d5c89703551f5644b87d490d7225c4354855912e22123e2c8970f8920b644b8854801f20b4007482b905a20aa3f6c82d0fd91eee41687ba8f6720b43d94813905a204a3d2c88b0f491ee644587b8916f22e445b4869917221a2429c8b910a5201e45c88068fe722e43f94871919221c243bc8c910ed2146464885090ff235443f486f91aa21ba431c8d510c5208646a8820913f236444f47a991b21ea243ec8d910f921ce46c887290cb2364432481f91b2207a40ac8d9102922c645888be911322c44444829916220a242ec8c110b9209e46088268f6f23043db489b91a2226a3ccc8d10f311d8646f876091af238c3b048a591b61d82451c8e10ec1228646e8760913f235c3b045fd914a17f22d7c89f0b5d227644e85ae9137226c2d747e1914616ba3efc8a10b5d06ae3ef81aa8fbb1f740d547db8fc206aa3ecc7db03551ea63ec81aa801f1ea400747a58f4a003a3d0c7a1001d1e763ce800e8f331e64007434b86de0d2a1a3c36f068d0d261b783488a73160429c44f18b0613c227ac58309e913ce2c184f289ef160c27b44878b0a121a245c585091510ae1cb842a885f0e5c2174429872e10a22cac57f0b2916462bf85908b2715fc2c9481187362042985c58926154c060e99300a5cb0ddc97243b787360eda8eac58923a9169e2c385a6871f0dd41c752a583e64a921dcc39b07714a262c59288a56f07d495b529b86ee4a6a947c0b3251d4a4e19a9292a4b7183c92d530f83a249c290ac78b24294a0e3229282a4ab0e7c92a5257873e495a41fc6d5107d48961cf9224a613177c0fe520f86de483a91ec39f247948161ca9204a3c301248f051d9873647628cfc573233d09d61bd8274893b163424e518d873e46321dac39b076915262c4854887630e6c1d8444b873e112a222c39f0889110e1cf8442892f163424b44958b1a125224dc58d09350c461bc8310862b0de418a431786f20c5a258c3a109610d761bb835c86af0ddc1ab435586ee0d52108c1f3042108360f9820c842707cc109519b83ea466a158c1f705610ad60fb82b489730e8425c44b3874212ca105c1f304150f8e1ce83e28a1f162c287450d8b161432285c58b0a150c3e1bc830e86270de418942b983ee0ae2159c1f705650ade0fb82b6849707d412543e5873a0f921f0c39d07c10f761ce83dc87bf0e741ef4447873e111a224c39f089112de1d084b68a0f162c28345098b1614222d1c5870b4515462c485508a9b16242a6454b8b12152a2a7c5890a9d46461cf91908b43161c2d0459f8b0e167a2d2c5870b494b0e1ce9308a56b14ac96152a387424a8a2e6c5cd256947762c591dca40f07dc90351eb86f247aa333c1f30ccd4c3605f80fa841f183c10747f191921fc243cc89710f1205e4648816a01705940c74ecda0163b32408c5ef10214c2e0b791d4a613018c30783e4a60f07dc395872505714c160ee80a701e6471a06cc0d901aa00b2981c5bf004248fa980c57f0f1616528cbc16d232d4bfe97f84bf09b2135478152fb86c24bea97fd2ff099a132478252ff9e46138488c52fd8e5215cc3a444b5874212d2805d2fd1d8e138480552fd899a132476052fb8ac64af2961c13125854be60e5836102b2061a97bc4cd2235447627084cd22394bd60b792f3819a0712978c7830b064ba4250887d10fe236446a888d10ea49f40ce84f4a5df179c31952ed8f0614842b192d125d7073444c81870faf20ec3eb52bd83a64af2974c15f0e46128429c52e783ba052a972c72b06ad4b8e7dc8f8d1d56131c7c852e18a42145c62f45998afe16621dbc047076d4b7e3028632a5bb1a4434785cea5b70de4097830ea5b307342b192d78afe1e0c93e92d58e1a4b4e44888c79192231a968c57f039a158c2ca52cf8162065a966c6050c5d3a16228845f1d094b2e786912909824482964cf33225e132c8bf44b58daa12d2963c1630156063a962c78d0cee1d1a961c58b0dfa0f4428650238b161eb495286fd0a193b3676690230996)) (q (ReplayFast.packedGroup 6 0x9ec9ea8b730b2e462c062888d1126493c3e188850436096c945c23104a51eae5588bb120ae2f9c9d793b30f562ef40ea928aa7674cd42b08bf88f572ac45d8905717ce4ebc99a8bf90f562fd40b3935ea75f4cd45fc85530ae64c3c5fa888d249e1eac5de8165275e4a323d5d30f111a21f4391815f27261eac29d8beb28022dca82bd33517f219f42bd874d090611fc2f884230dd21c9436586c90e961da43c69057233e2fec5de8bf50e46057c2aa853b261e4ec643f888ea6bf07540ca501397622ac4141827717f62dcc80980bb04a22f9c99a879117f24f9c96cc1d10f0e4f5a8ffc33324f5404e13b8b7305062fec5d881d915624cd43c88bf903a21e1c9da930f0aa64b649ee8be697632ac458981c917622f349af8097049a09448098bfb0f1a09ec5b980c5276e1ef43df87c310ca1f4444991ff17f24d542a985750ada4ef45f38bf5177a4f44395928d25ca2fac3a381b90d961a4c8e486e90b6648928ffc78b2766165a809d35f04a209345d88bcd16261e24a04940517ce4ee45fc878f2762404c3a590e30e560d845de501397ce2c4c3c793b10b0e0dec04b8ab1039215b45fa815b28160d845de872b251a4b943a3816902da1b2c15a80bd0dd2011402485b3244a404c13691fea8170e1ca03c1890faa20daa02cbb126be0934a048251179a2c4c05c80ad280a2fe49adc78f26b550163c48097156207244d989b1280e1d34a028361177a1cac94692e5250a1d2c0dc8169056a1d9c9fd8274a80b2ac40e49385260a031c2ac940517d5501e04b8ab10aa611bc98791b511262fac3e193bb818e03b29afcbb1179a2ac458981c926be2f9c04f8e6906c22ef4a038b73277603149db8bfb0f7a1f0c33b924f106a094c118825f04b6391c3aa82150711501e5f3823f251a05c40b68bf504a619bc2248e7f236a10945f553bb976250229dccab11626027c5d88bcd03921e2c9dd856517f64ee42cb535f97622f345588b13039219f4a038bf926be0d845de940b047e094aa05cbb1179a2c4c55881c90cfa501c5fc935f06c22ef4395878b089a2dcc062940917f61e349d9874b0b2e462c2b7888d11262fd4927887d0f86056c442821b11b2096c3ad868d11b614eaa04c6a30511501e3c785750e9a120c3a585f10e4a1ba2a02d35317e92ec65588b1303920a0c13b8bfb16e60dcc0628791280a2fe493d81e70b4a15d45f3809f01da1ef4927922706662ec2a02cab103921e1c9dd93b517ce4c3c33e93b2a8071e5c98953358f1e4cd2a00c42323694ffe0b0818ea7fb04c428753fb840e4fe6156802ca763154c2af93b0a7ef08fc94653f58d0e489c40186aaa7e705840b1802ca5b3154c2ab92d8a7e3059c0ca47dd8f861f729f7c87f10cd4fb645986aaa7d71894036931ea7d3059494653e78aae48bc5fa53e58be21ba29f1c15f0e461eaa9f0c7650eda1d2a9efc7bb115d4f7605d867d251606543a5816327b71c9c9ecc24b04a54f5e9da930ea7ab155c5fa878d0cee48ba8e3cbcd0f1626cc4d88553031606342cb88930f8603b49db80bf018e2dcc5f5837b0b1a471a9e9c6f90ef94f4621293cf8d1a12229e6c72f06b21b3e367877ca7971a3412f53c9906e48642cc53c7807a02929e2c65304954f0e399835aa5b34b640ca53c18e5215b43a553bf8fc6479a957c0c50d0e4aba9dec15906c206229dcc89304f64ee29ddc565013e07243c3930f2352223c44980670fa21f0c91880ed018a2dcc9dd8bcd23160d8418c8bbd047e4ac494653bb8392027c2b2930f11261f0c07680c504ee2dca9dccb730f864ede06280eca76b224c45b87c3111a493c06286872452236410f80eea767154c2ac93b18e961ca45fa53af847e08c493a8b72a75b1e4c2d253ab874a440a9d4c5f1236146de2c591b6a74f214c44953a58a52054a9d1c72902ce4d729d0c1d326094cde99b86aaa73f01241d953838f124e0a9cec78f0aea4ce29cdc7ed10894e668d38598a72f493c3de5395837e052a9c9c723084a14ea9c8c2430cad4e3e8d18314a71b1cd42a8538b815e029c0165389825e0c4a9a1c68526854e1e0629385870e4d2c0765383a69e22f4355538182be1c8c1a4537f82be14ea9bec2ad061d4dee0d881bf02994de605f80d304be1a345f553778c0a4dd602b923ea46348c40c453738c0a48fa9b8c5ef07614dbe3c99312a6db059c2a7536b8d0a12229b4c06d01dd4d9e266910ca6cb183c1f15363837203ea2d0c1e10b414d861128e14a6bf158c982535d8866153a9adc57526a94d662ef930926af47ec332535583c216929a9c43323694d461e584968d5f1dd428646a98d5e1d54354534f83964d363c48386a6971f1441b53358af24cd29a4c78b070d4d1e9248188a60b1e2c982534582a204bc19b5343818e12229a0c5e90c654cfe45b86aca67b19f405a8482a67706249248596917b20e445e533983ca169299bd32b0b314cd60ed85a4a6674b5c03d5331894214e2997c6850d594cb62cb932ba43222ea994c8650f794c9e3129228a64b1a3413053238c0a4a92990c7f711794c7e077931da5521ab298dc4531f154c66448887709e94c5e9879315a34e03ba989c52d262307848e95305870e20dc90c8596a5eb0ea442187dea5e320043f052e9913e223296cc16717e94b5e029805503894b2e3d287dea577179c31751a9a352) (q (ReplayFast.packedGroup 6 0x32e22d7c37706f20dec15982b10b7a0a6600e8212852f0ddc1bc8d5f28e234da148c3eb07f20a42147d4ab06ee0de41bd81f1053235646b18d171b220e4ca2b8ccb07da0a5c672845f119220f442287ed26120a3c105820d003616ec2fa824b113618fc6984297a956358c1f6804f00860de41bd85af1ad208341bb837b0b7617d414b8d31196b022412545afa9561dec0e1837906f608342dd849b24790a6614c8cb50b5e32fea2b8cbc8b5f16bca2b8ccc8b5f16bc66094b7197e18fc6694cbf8b5e330467e86c3197d3306a2b8cc0997f010ca55837906f6082c10694571092006c2dd8cbf198e1e6c22483eb107a14f41d4845b199133f62d783931a0e07c444e879f109352ac1bc837b04160834a2b804d003616ec65f8cc1088e0fac24288488b5f010c1c98d0703e2114431e8cfd051e1f7c2d78843115247a41d44d07a9560de41bd85f50bee084c02b8cbe99fb114402194ab23ce1fac42183a907d60a46a2b8cbe851f0ddc1bc8291051e2ffa669d457196d32d614c945719690a660f894ab06ee0de41bd8225041608346828d071a32013400d85bb0b7a17d41c9803707f2092c67e863f052e3424223848510921e6c3cf883d113a23243618cd31a250a5e31f839303e20ddc1bc845101060ea441e889b0f320a6414b8bfe99a70de41bd845b08be3454669853d011612dc224801d0b76084aa5bc37706f652d632a8095049552b668f837906f652b42d8820ca967529c68f54b1806a00cc67554af802a211aa56cd1f06f20dec4238011041552ae1bc837b2953183c0318212a94f0de41bd9294a94b192491254a38bbe479c8fd91d0a943006c05e43c18bee0f02a4fc53d2449527627c949b80b20f8aa4cc0830c8a10baa4bc081014952562078634a9270aec8f354918be20ee2a47c477108d5236207814ca917103c1d85489881e521e2f583b0a90b0ddc1bc948382221b5415c5481882651fe02383b4a8fb17ac20791d8a8f717aca3cc049108d51de454865ea8eb51ac051547388ee0ed2001c001000608f43fd82a091af202c46b54718d960acaa37d3df014951b603f80a49d0318fc740546b8f6e1f9aa34c7050f55519e2f78473076151961f985f7009e0f1aa31c5f1076d518630183e2a8bf17c4a2ec411076d516e20985eb076d4c6626e84cb26324c02a2cd1a72859515e1bc837b28ab015c10554538d0e1aaaa28c789270b073c9c244ad895a143aa27c3a113fe280c5038a0b094210942ad91508d9f1b4c367544d8de20a3418f82f8a8973b9485a82e31ed951263c99338a88f078409885a30eca1432a22c6ef0a3a1c329e7c0cb279d510e098814ca883023c042847ca823074406394110b3115360b887350a9950fe06680cf005950f60b18161287701d4038802c95631e3c5585439a6960e22468c1e711a150de33e874aa86b1bfc18b54338aae10948a441db83b6168aa18c1e523a550be0e893baa85b07442cc542b8dee04a417e54298fda1f82a13d1a3005a0a9c1895347a68e1652997c623265d509609d850ea8471bbc38851579cf6237c883845f22ad042e087810b0389508631283fea83f0ddc0b281c4a0af036c3499056a83b05941ad541b8a5a46c2a0cc69f01ba126a410c349104220c29a4c1d326914dfe391937ea74715bc9d1541782ca4a6a9f6c15b0aba49fa31bc89f27d918d631a85b10c6d48c60e487c50faa48c29ebc1c90f0e158c9eb5415a34e03b2a09c16527ed1f763ee80eca8231224a07c869112550361468346a81304ec286540582621432a00c165032510e621c816f0a9d4f3621993cca7f30adc18953e782d607129eac06701dd4f363b187670a9e06e48e448238faa208a9d7c1ff11b14eb6098927ca6f3056c29c535d8372153a986c3bb07fd40060ff822c9f07028c5fdc7bb10892fe63d287fe97eb1dcc3a54bf183b64eb25f5c37727992f9e6fb9001042e3dfa5edc04707652f3630583e2977b1ca49ae4b738f264d52589c3cf092d26ce80282171f050976927825c91a704bc0a747ab8f56234c058828104f20a145e68b7317f64cd45fc81d3261a26c62a992ce91a74ebc5f38b130f5626cc9ea8281050a2f345fd83610f122ef446980af049a03dc07c928d25ca06dc0b88bf50abe26c45fc878f23a64c4c2948bdb07662fc441f83a5094244324d8d18b0632052a469d3d516261eac1408bcd06c22ef43958377050a2fec13c8b73275e2f9c4d989b127ce2fe42c381e50f1e16948e9856d17ea2fac07a8075027e01c40e2816d11a52fae3d580fb24be02fc0dc8beb06b64f44118886d10164de29f3c1cb0aca4c329ead3af17ce2c4c3d5828104f20a145e68b7317f6072c3c4934d106a22dc914862517b64ee45fc856526094ee63c79312a76716cc2e186e8a75f2c4c3d5939d17f2073405a828104f20a145e68b7317f6158c986c6870f161eac2cb918b111a224c92788b724520774312821d17b6098403c930ca38f09149fc5057879e126a809ce131b6e08646e44bb18bd21ba2558c5750b49221645b86a88f572ac45d89013179a073c3d5809701762f9c99a8bf90f1622145fd827b27aa2dcc2cb91a7276d22163d58ab11762404c5e681cf016e025c055933517f2471c05d8be70ac21e2c0e7918b235208847d747ab9562404c5e681cf17624cd45fc878b20ae2f9c3d58bfb0cee) (ReplayFast.packedGroup 6 0xbfc15954738bde0124a3954bf809246c28d4c1d1235152f608386c3102552ee0c180a4a973025c12954b78de2227aa59c1d30f160e2490d930097f72fec1d454b1968a156464754ad818e07449ccd39901dd52ae2c385890aba158c64d54a5a6561aaa0fec5d903f9527e386948f918e22826abc587036a06f42c48d56a90b01242f7948ea797012440893caa84b1e8442e842ca8174b4c38a47d990ee1f629e5c7710ed21d1a9b2c63d08aa14cc2145363866648d299fc5890b1a47f604a8655089547a636582b6a35b119c8c4c5890b1a111422180130b66211a74fc01b0895364e06593ca9b2307346b485969b1f1e2434281cf1adf356c1c44d6d8f0e4c3c6b4d32b0d59358e3db87a09abf1e241c14d5ba67e20d26acc6c92545355e0c7857c907f0e8441f4d4d8b1216346a2c649088534f602c83de83b71e3c2bc81da9a771cd40b8835a9a73018c9b24d37a5a61c4269ac78d23f934ce08592989a6306b49b14d2f8c060f82696c7750d7534a639485489a4719242234d1f83d622e2678c6550891335602480470be217bc2f58cf1099a335470b4cfd84ca48fa66accf1099a3ed467884cd044a46247e78e9f19aa33f268dc08108b2028a67ed3090fd61f2c081802f21f605f408e4cf19e3a33c46d34cf3828e05040e24cf1844a3aba676c2cd1dad10b6040863d0859339e2fb83f3009e0f12671c2ff042133663958746885b11642164cd785fe0ad266ac2dd21f533460988508999b117c1d44ccb8eda1d9465ac6e70e8d2d9638094249603006c22347fd810218f422c91ad08591e8e8f38369104e1f9a14bc107058a0a8414b91e68b5700fc19d8101047a1ff48de87a30fc60a842d591e68537179402191e6852f20343f1423788a2339a102c1cb2815080e6a38d0d052e06cc0dd823719b2335c668818f0086179416291e70fc61fac3f487e70fda1f2c41488a904060bbc102829b19ce1d0c671818106d10a6e40691bd0536349c66542058676332c26e8ce31a4e1d0c673420382020e4c58085ad040a0cec1018cd4840b0a3c1bb8d1a84070a3c0f6837706f60dd414a836116ce081410187e10f3218e403e824a8b5b040408e42379a1a0a5c11b8cf1007e34dc16282511ab6177c8f387e3237a203467e829b82020a3c19d863f196a0a6a11bcb651a72010c2f282bb23ce1f8c40691bd199a08dc1268cec846f0cec6798239046e16b467dc00d054133ce19d825119f618fc679823d001a0a6a679c201051d333602185e50576479c3f1880d237a0a3c0808ccd06760a6c15085ad196b080411c4b659a720b145b28cf30996138426e8cb499731fac3e5811c996b32e42f280431a4632d48f387e71152349a65cccb91a6a1d0c6974cb59b26363c69986c91a3e32d2693c63d08a21992691cd23296e32d49d98d6c9a4734d46968d2f1a4e1b2468c8d1f8b661ba2679c5e5008633b4a5b8cb9196a33cc67d863908a24d5c8f34b65858a0a3c1bb837906f62d925d1c839119d2d9619d8b6504022e8a68dc37b04022d9268cc46f293d204e15088130fc134563c28711119e20e41c44d138f0a0e22683c53d08892c061bb837906ea2e8c5d28361160132f61bb837906ea2ffe58c8c0706c22ffa14bcd0d05160a3c65e85e50bc60a5a65eccbd1a0e33d2684c2151a89341ea4284cb1add34162de85b50c65340e00a8023017933fe14782151a7d33ae36582e5056532f6145828f19b233c467f8ceb042e32f214bc2971abe0b9410a8d3c997b03dc65e4cff85760b8c14b4ceb84a2356c01f94851aae0ddc1bc91e70fd61f9c3e588a9099a357c36582b9002a008c6758175017a11346778cfd849a348a677c63f0cc933ae081811c999f13dc1dd849a996b0ddc1bd8cb4999b09346944cc988e2529265cc37706f6192c65a4cb386f60dd4144428f851e333c6868d1f044a515c6608cb8852347ec330428f851e0a4465984770ef61daca5986bb06f60dd46694cb399920a3c68f9457249a0dec1ba867905110a466a88d0d199e08946598d0d199e176468f829123ce0b1466642919a1a333c2ec828f089a347ca5587eb10860a441d44cb39a3e515c6598d0c99a702d41444ccfa96635fa001c33b0005332e66a94b719b9332668f94b328ae1dec3b5837b06ea493435d8288997f0dec65bc375249a0a22659c03f296232ca426c6c925310a3e68f94a7051d21262e1824a8ff321343ef45f58ff20ea2147d4ad051e17d42ec85d71a0917d66ac85e51a2d0a3ea568d1f0b5e334c14794572956358c6ac8ccb07da013c021837906f6082c1068cc1003616ec2fa8d3b06ee0dec1258d3123ce35343f1833b237a1e6c94183c51ad21214223428f9a3e52b466985af051e32fc021839303d60ddc1bc837b044a082c10694571982341c00d85bb1972092c3608cb723ce1f8c3cd889b0c8a212265fd4ad197e347a147cd1f295a334c147822528ae333c65e8cb30e8613746644ce5a8a6200c46c4cd39a0a33ac66984dd1a29334e1478cd30e86346a669cceb09c23412663c53d096132fe1128cbe8b5f331c15d85af19fe33ac1638d02998f0aec66382c5059633ba666d4571975331e2d78d3b044a515c65c4cc186ee0de41bd8ccd04150a3e1bb837906f60a3c6bf8cc1198e333600e82b90b7a0832663c37906f6082a660c37906f633fc1058057044a)))) (q (q (ReplayFast.packedGroup 6 0x57d428d8a24abdf57bc53a55f58a4a57b2af9c329182d57c63c2878919215766887915b09864592621cc430a2e5762af7ca630a3228c2af6ca5f0a3a28aaaf5c5e72b6d572e2d986a0a80f072c1b294072b9557a61b2835f16512eeeaf48b1106c22eeaaf4c36506be2c9a2e2c5bf0b89579e3268446abcb27dc4a28365132d578e04380850389578602e83e0abbf106c210852b07c95516a989544abbb4cacabb55db8a565012aecc5151895310e6318523188534de2908d36abaf0a9494d95d5836e0c4aae9c13b2b5e0c5a974c57f25d2535a8edc55902b6476aae8c1f7062d573e1b293ecab9b007c1f055cb83960d941c242a986620aa2ae4c8c70e25571e69d857caad70ca4ab555c58af21d2aae1c5bd0b861a82addc58527261c8cadd431186260c4409b923e8b8b171435053fb83e24fea93fc15906c649faae0c165054a0d62adfc1f303ee0c42aded2d30e2556ee43f88a4ab7317fc31755b78bfe18b2a77c69b29dd56d609d95b516c939be86d8e6f21a138ee370811b013e38eaadac6d5062d56ce1d0839d0a0d56c630a889aab5f07dc1d086d50b9d56b6191953885530aa49c455ab85c23f12ad4c72302be14e23a9d1a50a191c5e36486e88e271c5c3a98712ab4f059c25b55a581be0712ad1c1cd150134de3c186e10ac234daad0c56f0a9d49269248592ab0b1434ac28506ab3f459c88783eb22754fbe9c993ef27a156762a881b70a1d429685890a507d6425a69bcd370b21566e3138400a6db15cc9b64d639ac60292accc7830b31565e011801d01bd565615291eaab2704ec18b558d83ce2ac2abac12909e94bae9758596aa07540caba958d1f9d56466768fb51d5e0b3c7af5249a4925362ac7ce8d0e0e3a42ac6c2cf05c63d92ac5c55b084a441aac0d5811f6156262129144ab0f149ca0446a78f021a9aac2c135096d560e1d285671ced5416a829116ab03541c7c5557f854a4a6aabec54f0a9205ac94c557b8f0e1662abcc55b18c955de3c38590aaeb540c75b556f8c4255baab9c56d0a9d55c66db8f8b07f23ec2ab7c5250f0e399c2cc556d821a0712ab5c36510750f262fd83c8aad305c40b484b6aacf04ec18a556589924112a3bd4770fcd475e8d380e8a30b475ca155125902a0bf274cd1851d32117c8925015884a4052ab1c10b096d32d63b7876719694bb608d92ecaac30c94606555f80be0842aaec4750765556e9338316aab3015428755578f0654f2aaac56f0e893ea67d68f8b07ee36da7c8cf911f523e542278fc8aaa7018c91f5551870a553e5d18714aa9b3c24a7f8f36aa971144464554987d23e62aa3c459091155160a4813d0a19550e2949404a74f4e9c2cc554190a6232aa9fc1d32a7920ee980921b10754ba639192e8aa7b1494a9dd40b0b3154e637887149f2354e47c884551f1154e6228845b1f4d54de20680591a5d54d69698598a2b311bc91e46a78d4e1c5489ac8c71169399e44988b70d4d399673384511cc939be2298e6e9d4344d48ac84531d4154ce0eb818eaa6301641f0552f8d820404150552d801a0292a95c5b50b620bfc671801d057152f60b08112a7f70e64a5e42978d860a5a699cd591a6516ae16385aaa633144c98c52a383ee4fea92ed2a324b947b62ee91eca4a3073c9285501aa02444aa6dc55529b552ee03f94ba99cb1a1c6725387839e4e1a925c51b2495487ea2b921ea42f0dec90b54fd821a53f2a6bc1cd29ad53ae0e894ea9a6b0ddc69a4d278bba349a9e8c0cb27a14e4e0af9392a76f073c9db530583a24c128efc55d23bd46be2bf91aea44f0dcc91355278bca549aa55c567295512b637c84aca88f14a4a234bbd8ade2ef29d2c1e1274923060f788c090771e2c41d552981a64a7a949c7912525467e2c4919eaa4f010c1d4552580fe548e31f823aaa4314f422454098e025022a8fc5e9082a4b7aa8ec5ff0c021df2a8dc6cb05ca1ba267ec60519f952062f59480aa3317ac8ec55178de20beaa8ac23f1a75544e2cb940f091554462df85b70c59543e03083deaa1b181c1f0550b80ba0712a84d5091db60b14759550985ba0b1c7b052518702494446c54ff89b613847984dfd9bfa53fca8083f3222553fea7f8dfe9bfb5424a7f8dfcaa13540487f550787d63e62a82d14107d645d2676cced05960b8c83d4ced99da3c82a81d50321120b8c76e5503859a0b2c79b550187f20fb489e54ff9c260fac7044d09851e0864684518fa542463c10854fd837a06eca7dc6cf056d53e62c680d3038953de0f9839d0c1e490aa6bc5590b29431e28d94d69beb37d422d845121b137d68668455218d37866dd8de1058a37d2a7acb9f018a2bc2a79c35f06c22c3aa78c655012a15ec2b98448a9df1a5c2e754ed8ad610cc9e685a5035a06c42a7876f239153ae0629415261d462e3c5918aa9d3031c342848aa9cf079c3cb85a2a9cb024c2a28448a9c71d9c3b78744a7cf0774471943b0b124f9aa70c72b054a0d640db830ea9bf076491a54dd8d0a35b2a6dc51311c24ec42c954d9839a06229dec1cb2779535e3c19422a95f12cc2da94aea9ab14cc22b8b4aa8f317c4a3c54d385ca0ad2a68c333029d533e43988c2a79752449e5526988e6355a45cc1eb117249a446054cd8046112aa65c2ff066d532665c91e6a98f011407b807aa98b0bfc15a801d19c5530e0a48416a983) (q (ReplayFast.packedGroup 6 0x5a9475d56bb8992138475856b3a1f6401c10c8f849ff73fec7bc8219219d52967558ec104323c22996c04100863aba985cf8b1ca3402410c91129c87394472182191cf140ae07b8dbca02b457c89c83f31c1936f61428dbc967b2cf48158c43180a312c37886a78c461a9a59ecc91182a31f45c68c7919063224100851720292c5e58b8b4516862cf437886230a2e1a9a815c1cb24c937160f2925e9b7b37146de96769c475acc6f7c321065a306a6decdc51bde36f46e282530ede1d9c3a382e503ba09e47114dbd9b7a3714b3b4def83ba596c0a64dbd866236f433d8dee9e8f1e1ca5295769b7b09e43044c3586c230d2600cdbd1e8e089410b902a8c1318241064b1b96360d8460052f18c8a4bc446052f38f0e4cb43555265a61659a291cc2a525c9399e3c38e670b2d388e0a092f31a624a6a6e5ce231b9608646dd4e2788be47b26e8d01d247238526e0cdc1205a3f3410b8e269b8349946e082191ba149961129264ad7334c4a9956b78c46598ab5ad30b26995ace636832518154c2e45e96649e4b1304269917e9c4b136426884bf1e4937369858d229b7b37346de82191c495a8e72582171cad078e0f1838e9ff3088410b8ff89b3b086c7a5405180a24b2a6cccd9904323672b4bce4b043e38f27a3cfc7043e3d1a9cdcecd042e5a8a973d1a125cd37161428dc4a4cb3d2410f8fcc9ddf3b8c77784c91dcd37166e296a71bdf56e48094dcf85364e6ca934dc5ad4e56e405780b5108e5acc9324dbf85e20bfc17747e5806a01bc3f291e69b671d1ca48874a9b5f5a5c6e28dbf1b5e08746d94dc59b8a088c10a8dce9b8b37146f756b3841e106ab58c5dd0bae3f32b57c5d90bbe179489856ad8c1248fab55cfb308a23e8ab54c60904da48fa6e2c2191b895a9e33d8cb49c0f381c27084cb2179381e85184cd2131377e2b781728d7f1afc3608dde9b5b381c6d18da9099236b2703ce0709c2132c70f4e079c0e133470056a589963ef2801d0031bf236d410c8dc6a007400c7c0821f1e79400e10b822520055a8e766821f1f9e447475b56a19f1a3aac2668f96ad3b188cb27569b8a2e3202932c0b524c959d69fe852ea4cb0a1493255c58dce5712afbc76f0ece1d1c65a95c58dca4b72932c2510ede1d9cae280a7016209e43a3874b2c0a57dc2be969b2cf6579c932559d86c259d2932c0f901e61dec3bc969d2b3a4a1c932569f9c1e08947d6559dab3a14bab4ec20f20255a6e0f99012ad33383c7d68217202d5a3eb46968eab8b09e4ae25697ad2e089c10d901aad2f42c410f8ff2ad1b5a54b468db6ad2b086c1108f40ad1f3fcc7b682171bd557163b380f90b4a15b4a1882512b8a1dec3b787792c0a093465a80af014e1d1cafb85292d1e5a44b08926523424b9ca8d833125ca05cc00e96938416404ab48c697244a580ab47c6072bea0f8c00f967aa0275a1c809568d842a3722b45d0971bd60fe48584a2f805207dc9728172945328bc2908a28ad13189c3128ca09eab3d5410f82251e713d567aa82171fb55a1eb43821f044a3d02b43cfb1042e406ab42c20120195a0e6f990e507f24322920c48d248158b60fb962c8dc71afc37156278daa589ab40c03f294559fe191918aacfb0d844f645f38dce17cab3dc76f0ece1d1c65a86e529dd59e63c38d689ab71e246ad934eacef0774b2d814aaceb0564102559d8ef646dc2a0959cace7052c0a881310a5d593e3c2964f071159c608584b2acdf55ec3108d68acdb188435655c58ede1d9cae255638ef61de4ab1566b9e4a132478356698f120e22b33c6f105f159963c486aaacc755dc995d32b0d5159869e49214a66f1e1c99b565f83a61e2c2cc921b2691597645e934cacb706bc0df80faacb31bbc2785657873a0e6c20c5655816a11f2b29c2b905dd58c634e96530dca58c2b29c76f0ece1d1c65a86e51d054fb622990a690470d8c907882327d959463c1851b2a6a431a99dc2b50b924682884c77b0ef2193c1259613011a071273dc1d12675237e73d915711be118422e9108a677027c2b2933aac9f2e8c389564d884a39fab25c76f0ece15eca1b56498dca0bba53fc36506be29fab23c8071031591602280bcac87156cadd56419746508ab1fc529029d58f616e8f20ac7742c438290b4ac7342b4b1bd16b0e0e459ab1ac1d30b3158ce33e9276ac63191cb17c67b0b9d58b6ab6802cac57475c2cb56298ede56cc33b8cb525b954ee3c186ef0a3654ea9d6c52b2759589e08884b68e8b15b43a25625a22e45041f68e16abab0a94aea8358879301441e455c98dc25722b11c1d12aad54fe3c2953eac4306b42d251cd8c9e4732b0fc3d700c9587631e91f6ac37443c8b48451228d586600b80250179585e1e78064a9430044a50559d8ede1dd4ace524982b24922b0ac363184d307e1b18c1eaadb1dec3bc81092ad94bce3bd87792bf64bccb09c0912bf54e9e9d383feac2317042e386a0ac1f1e141c25605873a5812b06c60707c9582e2298f0aac132f145d988e1178d581e36582b4ac0b0e7c2e2960381a6125a5ddcbbb179630941b18b34ac031e0c3c28c6aabff156463455518f0a5542afec0cf00c957ee327824aa277383c88783ed227557e6707910f07f2459aafbc5e92b6d57d630383dcab9716c4ae555ef9e263c7c2288f00ab671b949624753ab661d4aaf6d5ef2bda) (ReplayFast.packedGroup 6 0x1ccc32a835aa6d3073c9b4472f86b2044c39a872f09614c960659324ae1b1a3410088d8ae1707843c791eb0a5247742d1856d2c4d5c263e88831070159860e99660ac5f19bcb17570787765062b82c6850d555bfe0e796feae0744d4b0850c1a16e4304264909aae03154c8c5527d879649f40df849a8f6b346c3da842cadff50e407756fd8f0e50b2b7dc3cb2831200e3118781018a48a44019226adf31e04a1688911126231c45b870d2def1d7435656f5804a1122257c4af0aa15bce34380c527d55bc602496ef8bd646c2b76c649089557d61ee95f52dd7182c3be462daa3a18b2b74d28703215b2e2f791b0ad5307cc13a56a7856e0afab4ec1cf2d6959ee3439610acdf073c1c353afa49e4eba130c68704c2200cb08566d817615dc0cb56118f0259b246bc58506e61a3446b8260ac0b50e407655cd825e052a59ecb3d1e39558e0e7964eaab71b24258554f8c421c5279bcf372265545e2e095cca89b188c6c753cf8d960ae29e4c07b00a6016424d533b83ee04ac097933aa54f0f741f1805d239140ae02c807a95d70cb4b4e4ae9aa9e0e22571c67d0e992afe19a94de87071ca41c18aec90331dbc3b186ba87070e0c40c4ab58c5218ac92143838e520e0c1418acc90331ca41c18acd10322baa555c7812cdd2a6e09d940923ba554caad48198f021ca454d86870e562afc1b7871925262aac56c8333156a0804378944d1032205c40388a10352489a56cc1df071d0e0e1c1837d05112a263c281d3242a14949e443838e52247c490876f0ec61aec3098aed065a2a24921862915b20e0c3a686d915c6593c0e381d30b4a2ba2571c5110a4a167c57443838e521dbc3b186bb15da0cb43958abf0e720e0a544c7290ede1d8c35d8aed065a1cac55f85e90e9a0e0e5718a8906c20e0c14582ef20552b8e2a9933523162ba21c1c6130e521cac55f891f12421c643c28383106620dc4178817118e486440f83470346066c0ac951715122ad499a8ae9254e1d3436c85e90e26431c921851115c6180ca0452a78aa646ba815c7291556248448f872b157e1db4145828d156a40ac92185e92b2140ae3028def825e0c5a6decd93279e21ac4044d918c0610343184cb58f0e364259ecf0107d63c3a598c39d254d09ce13996c08b8b158c2aa8b30876b189435441e38ede1de43b387750b8a5b2c6de81e303ba01c4b5395eb076e0ed4469921f04f20a14a189605196a5434a028b3d214a37bcaf5962c967b5b8464290ac876b0a142e287751b7a01c40ee902b2d52488407a8279027e1444b5396cb0ece1dbc1da8747076e1b9436c874b2bd6078c3bd9605196a5434b088b3d27ce558cb3a85752ba659ec91d8c19214959eeb70920118f630fc63c8b390c465b9a65ad67b076b5b2cb538dbd00ea19f41da85c52bd601c40ee81e30ece1dd465a943104f25b0491096e9280a5bacb708def2b3d5bae3ba94052bd642b48528c84add3181c1f196e58262053ab6fc36121c95ac684b83f52161492e2aa924aad371794b5856018f025802ab9c7292ae556ce39295b2ab6b1c04ada42a98df60aa29b6c72926d9559e3809566aaa7183caa944ad826a12b2409c1f11025513e1cf944ea7eb0dcc9fa53dd8af64f7265acdbd00e201d40ee85c52d961d9c3ba96df05e20b9c37281f72d3658c4b60922101ea093c65a569b87420e74b3a55eb8ede1d9c2ff95eb2dc61d1aaacc0592ab13216b4d8c8f0a2632126f7cc430a3e37ba60ccc192dca315a60cc321065a3062b73c1cb2c9d5b961928c06adc71b9c3195679acf255eab70d6e1064a0cb46024ff5a17e3dc410c8ff4adc3305c1908c4aadbf5b7499c55eb8d6257aab6ec74305e158b6b168223043a3d12b16cfc1042a409a953c6070b9d3fce8588ff304323db2900d0b31cbe117c84b51cd8f06165265ac76f2ada58b495382b88c8f406c10a8fb08b8b0a146de876f0ece191c65a8747027a5b743b3807100ea07743bd87790eea03dc07a827904a607142e2961124024732b4dc5212d355b7634f96052cf736f4b3d80f72daf07d412956d1845a5b1e3f88832986f315461b8361169d57b653084a114d5574e3268442945308647464647945202c40cb87430c8e034c34f8dbd00ea01c40eb92c72c0a58b41774a298c8e5b2cb6e8a291b7a1a7cb60867b0cfa51fcaf5930b07ea135c78e4a298c8e5b1cb658dbd2dba04f434f877b1b7a1d9ca1880d30cf619f43b7960514521d2417781f727ce15f2514c6e5145253baa99d5d323b9191e6de8647016209e42e29611167b50f4a994647ad8e1d9ca1896dd1b7a5b2cb6b867b0cfa51fcaf58647162f5b4487f83ef2225191eb6e87752d8e5b2c6de96d7280a57b4198813d0cfa191c32c83190ede36f43b38779243e1dd4b6b940505021dec33f80f504f258449f38443167a2c5ab6ec3312d965b1caf5876f1b7a1d9c3bc921f2da95b6e887845d1d115b6610c8f36adaf0164a8656d59f5a405c10c9166ada704f40e256d187d20fd489e56cf9d12451c229910ead9b0f2ca0456cb80f236f2b64d1f325fe135c25e8f289fff43cc7ff82191ef95b1e0a48dbcad873ff4b618f7aad8b011c40856c384324392b60c0572d5939fe2278e7ead7f024c2a38172a303390c0be94a49e6f46042658f36ad77132427096bb04323c9ab5ed4a50432447489956a5ad76))) (q (ReplayFast.packedGroup 6 0x1b44258582183aa507a7b3c52318d93b867b382df1dc13d9e7b38ebb05923a9a7b3c2c705c23d9ac0fc7410e761df2aa0d54107fd607629485a6b0370c54c0cc60b0e02526ac0bc33325b544963789124b02b0cccab35813a21e45ac2708f18b02314a49314f899e42132c8b14e738a4a189c9d34d6b88be114c6b54e459ce6391401e8f889ce700ec0218e72b01f024c22555a5abc65692a99c3d10e0254ca76dcf2f1d660b3476d580da2d63c648a38fad1172411a44ed1b51139602ea45811123b9602622890a6b00f15bc8ea56af9f1e3edc2658eb2ad371b2425b4f95ad5e5a6c7ca85d31f2560167e087071f8903561bd80d501260712c01c4d922e9600609a850a99b31e4466c50a3a13212fc8514f079e1a1344783573583ea01641ce80452e695ffebd68e8caffb0f942dd844aaff70cec7f557f98102028abfbceb7058e3d92bfac52118a55fce629851b189d5fc602083a8afdf034c0668446afdb3dcc3828f76afd711448b44cfb867633ec11e57e98f5a09d2b06c6932c1933561d98cd507615f9e11f8274a763056c9d857e5839a15642cb57e39ef608846f957e18aca4bcabd0c32517495086abd889110a25082accc1d12b31564e097955ea9171c04ac9546583be573244ed7a1258500c602785f7073200c42e981ef00fe18fc44e87df0f3e1e9425294649ebb117c7ae9060a0e319442a18448a0db0d64a5a506bae2e12da7aeced7089a3d7400a88470bd65f847af822520f13d76bf197e108b211848358f5d2fc21134a4585f120f613348394f5d889a41b47ae90771dfa5224838506da0da3bf48404f5d9eba3bf41128f629ebb08947ae506bafc6116423084c120e641dc77e906aafc75f84226845908c2170c2da884700265f8c260907720d6548483957e3889a522ea4582251ebd522e83c948b20e95f862268ddd2f6a011c83a880f09b241ea82fc6c91dfb14f425b4ee19dc20b2c16e905e9dc33bf41628ee0afbf43e427090ccafbb145c38a57db8ac6462a9a5d34b01d5553e377851d2a9d5f660e4809f255d5f5e1b0934e90bf199442f9282a76307342ac9271276214e2beac5f107ce0ec29e9c5c3096d162e2c593d2afa71b3c15c48698ace49fa244c4250e46057c9c997cd1106067c4348488afa309ac91f40eb81d6067c07856f78f0220cc41a88c7116e5bdc38a57cf8aae1094be6c597276214ea410c361269e056441057cb8436087c38a57c98e5649da995d32b261d5f1e92293d0af8b059c2b9922f04a20652be1c57b0e995f061969214af7f0804062868711b24e5c07747798ede1de43b3951d24655ef634397bb8f0e35a4b7e4eef8a7e12c2703ce071ddd5ee634d949aaf5f5ebc74857b7ac4e2d92bdac41117b55ece4ff89fb00595ec6311822c853f041c14f531ba6363e8abd7d11708be45dabd6d11308be45cabd5c64908914fb672f93ed212d5bb623d96ed09055ea65ed8847080e16d4ac2546b88be3eca85bc03b23ce51ac050509ba13642dc2658ee8af4f16ec2d9862eaf4b16fc2db862eaf4717042dc862ead5307d4b5457a1a3ba1eb2bcfd4092aa6559abcec2a7061d5e6e2f58603080a18cabccd3f3031d029601c817d014954f6260911ea9fb04bc1bc877d24420c5c198835129f9449629287830c4e0c9410095392a7a230c0ce9124af2f58bc3a3405183da01427c1cf83119141fe20792de9db341fc77084c91db141fe27084cb20fd5e56235804901795e4eaa980dd2e3d486eb7e921b2cd14de62ae937890eb21fc43a579186f61a743be578f83ae02c40ca5347839a4d1abc6c6750d755e2e3c79354af131e3c2b6859eaecb14ac94444398ade10e20b7c16f2ec95cde0229736af0f04c4bc2c1d502995e0e3c686baaf03100cbb95757aeae126abbfc56d26a95df6197927aaef705c439a8358aef320e41c35745882e5d1420f577797461c3abbad23505115dce2f883b0aee317c48d880170b9d5dbe34d83d509355db62379224aed71b24944527d8ece1d9493e57698ece1252bb3c3cb275a1dd424a576582d600b2bb1c6932b6d5d860dc848f0aa15d7e31986baaebb07842d356f5adea173a988c78f26215d6e04f8204aeb3125424b87752eaf06fc287575583721542b10c7290aa14d7624a84970ede4d729c6c171271955ce3c7856d2c4255caba9c72d0e62173aba8c7290e915d3e069849aae9b1dd4246850eae97180437c85ceae9313e429e95210b8612c2ba3c2652aa55d16023884690b300f4215885907515276205949c912f00ec44b46458b0a1604041864508615d0e2c285810b0615fc65383cb19455d063c79430ae7f011c203902aae7b123caf0573b8b0215fc2b88577190d5cae0be972aae73149c931442b8b0a1604215429d8d820b3414e5737811600b2b9ac08900595cce2c285810c7a10a21e0c5850b060f02b98c047082601ea215c08108555cbe02783c2853f1b0c14f572d8af62b8a217c63d085d5cae3e587b92a5a0472b94c6850ac632d2b93c5db0cbd4bc60f792f0ae4b52d48e457238ada2342678c09519e15c7e031971eae431e4c34985a50362126ab8fc60f07c15c7637e850cae3716ec2d98632ae331b3c15957178da21b343be57158df21df4368850eae27136c2708eb4ae2318141084823851a208a363c6c70d8a1df2b20c1cf0f0a59041c4570fa44a) (q (ReplayFast.packedGroup 6 0x31c07687bd30be219452d842526d54cee1cd839d2675437622990dcacaf297cb26c52114c557964ac857b147d552e19a927aa8530e6c1ce936f3061507e2898a74a757027ca75533b80f21062947c51123ad48464f2938d14b5061e0e5815b030d476e4178380a3af0e741d08cd0931b06f43be47fb931a2d944d042a186324b6a083c10706760a843fd9282a32b3e741f58fc0a04f617cb518575232910c6007886108613cbe0f585df0c7a50a48f34e0f80f617326f0c55b14cd36f60e891d70b25287e16f82dd1e5d284e14182f494170e6c1cf8a078cfa11e24ffc9ff0742280e8ad84cb1e3127fe1cd910e932f18f422886608b9b0e6c1ce913b132e173470789f70b6e595c4ff49f793aa409c10b8fc093ab089410f8f44932f383c4cb8331215a08847d64997acae265c2e4802b13ee275415a95091ef92756b2b89f713aa265c501832724220bd2501c3a11f6e0e7c7d289971efa281c1af8a030a66289a503c5b70b7e4ca49818f450c66087c7e04a0386fa52ccaf281db145527deb2b89d5132e27dc83a82c5044a280c87949f7acae27544fb82250442085c50190bf05fe409a501c5b713ff16fc31949f78b9200ac15a9075132e0b141658ef693ab595c4cb85c90056275415a8de093ab595c4cb8de12cae0e741d08b65144a38642e4802b056e0ce42508a2693731774aa549758d0e1a144ba982f146525c6343868514b260bc4c449419e5e132c8bd49118eda1d1a433c1d7004e0064a0b933b283d1efe2ab93ee85eb219c3df839b073a0e7cb018a0313aa27fc17a894126da282c21293aa85eb27544ff89111426219c1ce87bf073e580c501932912e2032c346851f0afe0dcc2e4802b00420e6c2df83a1039a15942c9888d10ca122c9e883bd1416281c9c6957316ca0ae40ab821313720e943d4900905ea41824eac9111426219c1ce87bf073e580c501932912e2032c346851f074226540598a0b128215640e68593111a219424583bd140e2d94c1d89b890cf244450987bf00560084013801913ee21a443397b3016625040e689d530d102ce4ca8027073615ec05996ec942f15548d749d580420064015802713ee1efc43488672f662654505932912e2280c0658911142603841b9839b0b7e01e4aef96570c26144450f983f0f061284925855513aa285c916928f1282476c1cd83a1024e45842ed8e0d0f6244324cac56f308121a61ce839f2c05219e4888a130afe1efc994897106e60e7c1d08a030196219c505938d233e6104ab989d51282154c0ab81ad039a36f42c9888d111e1ea43e88869132a59b45038129137201e48e54dbdaae606dc4888a13073a0e8428885132c99219e4888a0314264ca44b88557084a4f449f7886710ca275443f888d30c225049f482311b79618645f87512fc924463df878f122227dc29694309223617c50587bf273a27fc1ce839f07ce580c501842530c11efe994828900560084013839b00320e7c3df97b30cea244423e583ba24a287a488c9110042006401580270f7e5eccc1d8575142615ec4a081c90aa64ca44b880c5012e03b43e1889330e960ee01080190056009c3df983b2f651efe3df9870aae70e7c1d096208f7f2444ab98a1303a261bc2a9932912e21efc50593d110ca2234c3ac5970f06287a3dfc1d10aa60e7c1d0938d233e250404f87bf285d5b2628896c88f7f27540ac87bf0f861f4444994d9235e4ae2ab9c44d30c655cc501586f889a6104505986330de280cab98a12b0e707440765871b0c6280ac37c39f30c650cc501586d818a61ae0e894150b2d5a8e09896a2b0d359b45035867a476619614280bcb0c70e741cf9828a65309e49944a178cb219d450b868525e561864ff839b073e4eac4fb585f8ada6102240c39b073e02cc2bd8480b0bb1e0498f585b8f86224c2cb531f818e1a14311931eb0b30c1c108585783be0ccc1c756a3873a0e842948508944f0e7c1d089d9271a289ab4bd697044a5a8ac2ac9cb16ca297ac29cb65137961461cd839f2475613e32c86aa920b24145b2891cb09b06b491a584b8f061644292851b122659b448e4d699ad21642c24d84914ea1e1c53b58498f021e0c538584783b20e3ac22c45122914ca613b9328b08724e45b28950b0830e7c1d08d28b07f0e741d086f10dde26e45b28a06b07b0a94174532984f64ca2c1dc39b073e60de33c8478ac9b1424503557393fe24440138019073e4cd4ab98941017a282c04f964c9557149455544a58246129427a566d873a0e84a23c1310a561422994d329142e2444a238a0b306e01b4b3689f6a88f4ca450b8911305e280ca23806d13ee4ee45098a1f0aaa60e631194dcacdb0e6c1ce944faf4a106aa23c531142e60bc50180c7073a60e4509983b26d621b43e380ef039225042bc966d288e513ac1dc02b0042009c00c84252f6615d41cd83a11bfe38342618e10a653285c488982f1406031c0339837141660e4509933503c22ac44a089ff03921094077932926d560e6c1b8a0b03a203bc3e188930aaa4c3ac1bc39f07424db439489410a92154c2b7856d13fe284cc1ac09f235160ce1cd839d30635e9420b582f8d3e0e741cf80dd093960b68bc91230992460ac15c0bb0901562e1d2839b073e0ef4ac58a5ab0531a4c24a5397a85e4e5c6c9474f81ba1d3ac13c1d50325609616f8f60b047) (ReplayFast.packedGroup 6 0x58444708a2b14be14ac4ff49f58e461604c17984906de09fc512839d073e155c2c8921913ea5ecc45149f58dde1bc44b493e3120900c61b7827f144a0e6c1ce839f0742299c4be8971124215842bf8591018a5ef434381d129d6223444992f3249e227c3e1845908be097c38e80ef21fa00c48824895b09228941cd8895265227d4342848914ce25f4490856103a25044a7592f3012e48aa44ad849144a22542448a6714d624842b0859103a6504444992f30f8661f2518d2fb05e927d65388a6b0f7e26124b0c86910ce258413c89f50d0a1a344c249f58b0a61241b7827f144a12245338a6b12fa1584abb888d2432493c4b888a305020bd495e83411b252626191921492e30e741d086ef0de242f24b0c58530920dbc13f8a25073a0e8451f8a4312ea28ec92585550e4628dcabb892d96ca2234a5b89bc891324b42ab8488925b0dbc13f98312c8522563ad868514e229ac0e9815f2f9d219ec24836f04fe28945288a55149a15fc92585550e4659f42c886f12432228c34389772cfe4ca213fc27f12e227d213fc3a1073e4e345368a25146229d444a8a4704fe29dc2b09577111a21944b0892d27d2219c52c93d1047e2622433c58d2dda034c0f1886692e328945188a75112a291c13f8a770ac255dc446887d12c224b41cf936d14da4e4cc3d427f92c20e8413f919f14d909fe5188a75112a291c1ce892d2a5229642b08a25050e0bd4980888d10ca4f4413f4961925a22545238a3114ea0e741cf92490afa29b44b09529286629624b0c961249229b40ad8971146229d40e6892d112a291c2b08a77309249c490e888d023621943d581e32dda29649e88279131149264b88961125a28c453a8895148e1584512839f07424e34ab98157249261249a38281257149264fa8971146229d44b081cd125a22545238561144a492414392b892e328c453a8961125a2254512839f07420a0417a89710afa4e3497d89f492e328c453a8895148e1584512892d05020bd49808893116e1e2c04b839b073e455c32c867714ee25c4355492dac9a26244969837146229d444a8a470ac228940e88593112622dc4468865073e505404f896126da29b49e88a5931060bd43c5945330c629dac41c895148e24b4c1b8a3114ea07442b0828314ee25c49795415925a59344c480c5146229d444a8a470ac228940e894150b2559365188a7526521e2cc178a59125a60dc44a8a470ac228940e88593112622dcb82964cb06f24b4c1b8a77310609ec4c458838cb228c453a8895148e158451281d10b26224c3e1839b073e03140768097247560de5188a750f0e25c444a8a470ac228940e8859311261f0cc1b8989305e2964a08987d88b250bac1bc787144a07449da8592912b28c453a839b073e225453b9849132a29b42aa987d112622dcc418989310a24b4a75983728a56216c3e8893116e225453b897114626124c4286aab10728c4c3e8895309229dc4b88893116e1aac5188a75112a29dc4b8899514da61f444987c3113220e4994982f14b2620c49698858cb261fac41c1d30aaa59a40638d6d044e03bac3eca3114ea26545368555112a61245128590b0f721a452c4895932a2252c1bc65930f522561cd839f306e29b42e485b70af6258444a86e930fa620694982f4b0fb28c453a8555039a61f444987c30cea0e6c1cf987f125a11f413d8097276e2622c3fc39b073e5952c3eca3114ea28942c9489592c2056c5188a75039a155451288950f56046cc3e87d1111e164a44aca3114ea07342aa8a250b2619d43c6929305ea28c453a8747112a1cac4fa587d8cea0e6c1cf818530f7025c23e587987360e8488684e122c561d679084c91e0161c61d08f16a2730ef489c4a31804e0e6c00c839f074261c4c3a8a47266a2584518892d30ef02f404f923b1d0e39d43a18a6389923a42518d85f14da1e3cc3a8a4707360e741cf83a12c0650c452c8425220645141d284a11462149c53158758aea61c61cd839f140e61c223dc25108f561c60138019148e1e3cc2f9335267229b44b080bd125a156c04f8e8a84ff09fc4c456238c4e0c94b11586f817e03b2b76c39d073e5bb2a6bc78329ad615606380c5129a60bc4985843a65224c23fdc39d07421bbc37887faa62b074498a583f854a0b9ac19d7c105e9527ec18836d144a60ec310949ea9bf1e54a6f5831873a0e8437786f130a95da606380c5306159f61ce83a1137e2d945244905873a0e844824969873a0e844b48b6512f1595e1ce83a10dde1bc4c21564d84f629da947c0bb032d42f652d8b65138d289628891d7144a144cbb490bd0a2e4acc53a4a2594c642f4b26852314be4acc51250bdacae4a3c85e983f251e144c85e5657acfa4dbcb2b567d8a2260ccb2bd28f2ed242f2a0fd67d12b14cee14080bca17b595ca0f8511004e00645318523144a4cec0ed85750179428e85184d5097a42f2083c6c3020d61a60ea818f30c306dc0a757b38cfe1252b76c0d30939507eb7697b3307e5bb428d97b3283d60fe28b8a7486db0db41b99329130160ee342868730632944c178980af67144498857698a2a145c51856ed8a22475cb268a5f2dda254428881daaddb593452f85112dda28942918a62addb0e741cf936f14c24cec48e97b3146e5bb4524976926255ece9b7839b0b7e0e741cf847d2576105ab76c1c9013e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4c3748481124a24041b192ec89030df49949293013e38ec4d5896529d60a0c4d7430987360e7c33e982a806300c43c7935500624cd443f848904fe154c24083091486252450981cb06c223c4b518a36861312040188489073e0e84184982f0a022954b5184252bda4512280c27b061312042a98027067200ac018933502e612241cd839f0a022614498986312ee4e4c44387d706120bd49de80970cee48ea184c87f266a0e6c1cf830924c51406240855300624cd4244850112ba618c9f7894c8613246c184923a8a0312042a98027067200ac018933502e6122413f850105ea072c1b088a330c65a8c47893ef149123c63c288e12ef2221a451c2f506c21e140af839d073e228cb0193ef14a9228e17a975b1251140643f933507360e7c931891b247649ec184828112524c0c04f8e5304020ccc4e74309a4f6079c1ba85870b92008401385bf30c60a1c35980df303e071418485010e05120613f87810aa600c443f933509121c8c2c0836f073a0e7c1d084811292595c3fd88a32b7621544a688e12eb225423fdc39d073e19fc342849512991206351803110fe4cd4244827f07360e7c1d087fb05ea246c478923b0e860a04bd288fd06c6120404f892d9cea298c74348fd8c464392478c87f0e4616041b788fd11e1246e0138019267523c63c0839d074225d445186ef0de2614c51b47fb84fe1e042a9803110fe4cd42448723004e0e6c00c839f03960d8447880bd123648ec3a187fb106e4d323fdc3610e460e6c1d087fa9237245c48d966e91e30d8401884890e4623c49a7891b906e23f642a902726f123c61ce839f2c060d840e58553091209fc4788097277a1f3c3e8887d10624e4c470960f064659f2478c3610aa61224391839b073e0e8491d8743269e20dc3fdc7d510aa4be49bc84cd25811226018878f04fe0e6c1cf848914d61e0499a895510fe28ec2b388f111fa1fec91d828105ea025c1b081590f0208123fdc48914d600c443f8a3b266a1e3c13f878112aa159c47888fd03ca0e6c1d086590e861fec1b08905a1be432426490e891fb28ec4aa8027073600641cf83a130ee2482478c15911a24ce417a892106c25d6a43fc39b073e15d450347fb92e2289499482f512fa48d434383190d4d1226018839b073e19dc244857508f112260189335004e19dc1cd8019073e619c51d4031806212241428a6704fe284c390c783144a2484a1686ab913220e4be04489891200c43558a130aaa2894980888d10fa1fec9c998630e411fee2aa827f144a0e741d0924b146e2d9445289bc8e4309fc512924b11f912263558031147e1c8413f878530c62944244868d04f62602390ca3f0ab64ca44c0986327de2942355c03104fe1aac33a844d02be0ce41cd839f08f211f42a995e50af6025c5098785283e0812355c67507360e7c355857b08f11aae2aa827f24961e0cc3187230b020dbc512839d07421aacb2b894d12a22d9449c88a5265224c4346889f111a1642355ca250d564bec99446ab8aaa0734512827f29ae223c3e8927f2496618c51886ab25262592355c27f0f060dbc51286ab2cfa1a3497492930ff51aae512878306de1bc4974868d25262672240d293120100c613f8a25073a0e7c1d09849006212045388a6b249615545308b65139e1aac2c88891118e1c8499489850d1a5d6452a47218de22894191883b0e220d8436c972d12b91c76b368a2c8d570e741d0924b14c22d944e786f10e4615fc2aa836f144a0e7c974889f12ba22348d781d12eb202cc494448180621134c24836f04fe28941c886ab11e2299c4b8857f09022934c17886912fa248434381d12dfa5ef444693370c2a186c376c89f0e3a1c848fb44818afe25c41b78a250d0a120444f87190e3a1c843768955039a158c968888f0fa249fc4d19881144a4bea376c68511e211343768a252c6a224c45b81d307224cdc356861510fd1bb62bd963305e912063428a25111a22cc96896fd12aa2484c2784808d5761241b7827f073a0e842c087230d5660c4c1d889f114622cc42a86ed1236272c5b28a5f0942241248dc581309260ec13f9831114621e4512886714be246cb36984904fe0e6ca888a2b0c42527c264911292371604c1d98311146215444f88b3120b4de422695e514a20e6c1cf84790cb25c12433c4a12ae91bb61cd839d073e0e8433e975908f2297c2a988e08d57612413f8a250d561bb443488670d0a1a1c4bb924b0aaa4ca447ed67d114b0c8ca594867b09209fc2aa8623144a35a2376c7230b020dbc13f924b0aaa241437886ed113e2234c2546ed8d0a1a1c48d982f11f91aae0af872306de0744a6d827f144a5bf4446887d03a2160422685552f9a14e4253886711de1aac378889f0d0a1a1c524982f12f11aae51296fd112622dc4468391112a227c3558d6d0dda18f443fc61b23ed219e51296fd113222340e8839d0742219c44a889f0dd6143c08f87db018a031c43f48958d0a1a1c43fd67d305e25a2433ca252dfa22340e886f1113e1a14343886726520c8c90d4867873a0e7c1d0975912ed00c6c24836f04fe0e741d08961006228fc52189751476245c925857f0aaa1c8c987892d146d00c613f839d073e0e8444a8867006229c4535924b2eb22982018c89510ce60bcc24836f04fe289401885810e4627d4c18983b0ec222942ad88b710fe) (ReplayFast.packedGroup 6 0x164451f827f0e921d2c36c86772416188452143a78b2228941d0852f103a45e2010c591144a008400c83a70a5e383a1d3d1d71416154c2df95110b2209fc010839b00320e7403d8dfd074e28ac4899839145916fe1ce83a10262143c3ba87650b6e16fc33a975e8b235a8c015839d074221fc51b881d107628cc2c89139144120ee43f802b103a618c521883b0b22288241dc27f07420f9c310951122bd207601591930e391f5e1cf83a124211c760158031073e0e844ee938d147516462969428874f0e741cf83a10a5e5d6451142fbacda297a143c7830b2100ae015839b073e0e84881914509963c4a015c28705f60e9c2bc802b089a009c00c9864874f00ac33b985085f70bec013844d003200aca248bf1017a00ac1cf839b0cee455a17dc02b0aa62dca143c2870aa6610441d428780620e7c1d08287271a27b417d89e107420e7c9c68031233e24f413f8783144a164444987c300560a141d3809f12110e9e142942f12110a1e0159863050d0beec31802a850f00ac226803104fe28942e485b705f61e0c2c88891118e0a1c4f083a70afa284c39583bd0db21ba4ae089bf0de20c8c38843bd8e564b121d3c03113c200ac3c6872b0cee1d2a143c425050e271c13f802b144a22945094287806210944f4802b089a09fc143871d074e0ef42be43a784fe1e0c512859111261f0c490803113d20e9c4aa809f285d1c761ce83a116ca00c44f4802b04fe0ef413f8971089a0e6c1ce857d12aa1c7403c841b2222184c264920a8e3b00c4512839b073a289c29783a52b1644021dec72b12e2570450988f113450a1e212839d07422d9452d827f12e21e0c51285911122231c43b802b00620e6cb2c83bd144e1c7449080790836184c14387d70e291c7651283a104fe1e0c2c888930f8600ac1cd942f08b2114c33b911e85f7299c2128a50805700c41cf83a1005627c49c68a6b05f657b41cd839d073e0e84bac8a55084a1c7488142fb80560e841cf803113e24e34535839d05f62984bac958914a91c761d2871c85f70e841cd910d04fe00ac01889f107420e7c9c68a6b0ab6225446f8a7105f61bbc0b285c90b6e23f4374929b2afe546c4e7984702520bd498c83231dcd0bee37783a1073e4e345358a250dc226bc39594172b820a2c4e7812910ce21ec439881d111a0bec98091af06320bd40e3838e91fb0e848b148dfa66a225601583a1073e00c44f8938d14d628941ce889514e2237c52a842513fe5a8caf68a61226e0ef42968a2c91bf00ac1d0839f006227c49c6886912ba11340138019074202f4494809f11be57b474348df873a0e7c1d09758912b00ac1d0839f006227c49c68a6b12ba056c2ad844d04fe2894013839b0032163c3c192d10afa22344328895130a4f4452a8869017a24a4480809f1cee132c90e489587420e7c9c68a6b305e50cc52a47d785ea0cb413f402b8fae00ac1cd839f2476093c3a1839b073e225498d88df229e114c88b48df807600c413f839f07421b8436f91e70fc646f446f84c908a6451246fc39b073e440c941903e912b0e6c1d0892c8faf00ac2a9844d006209fc5128027073600641ce8097112a1b6446f80bd049a15e49f4890913da46a4b7c87d700ce184c20d89d8912b00c4015889511bf03dc13c93032f4a404a44ac0970aa611340138019073e02f4126936d0af24fa44f689e912122254a7589e1305e25b244ac39f074210948a78f13099a45121d3c165304d00ae01583a7049e094446f855b112a240246fc5b70e564b9494681ad12360bd49f4984104fe25c44aa8567126a1d243b2878f11be23f249ad3e9308225542b385b70e564b9494681ad12360bd413f85c907360e7c374951b2472271c19190951cc122562db802b0e560e9c12792e5251a06b448d82f527d2196413f855b09422254498c78f0b49246e3c8838f2a361d2244ac39d07422254c1d8a5f12b22d940e589cb0646499244aca2529663d1c191889491bf289453394b306320c8caeb89c6874f00ac395844d07360e7c46f874b0f1e4f845128027073600641ce83a113fe59d412693e9017a03dca27402bb08200c44f4855b00560e9c1cd839f0742454488d845122f90e9e018984113d20e741d084a113ca4f849fe402b8ab600c42e4802b073a0e84128890109420e9c4f28b65057124061cd839f0742454488d84531d250e9e2ad803107360e7c25089e5120241bc88390d91f4e39141d3829692030e741cf83a1084a5d644f048fd9346299c478c3291a6d228e3b68748907715846f045019d423a1488584591cf91206be09328806309fc512803130be61042a984810a020a1414082f503960d8419692bd306229c431195508a03120401898410aa60e848cf985f04fe25643c18a250b22224444988c7116e1404142895c8a03595c51286230e2a48a41969842890300c4c2085530742467c4ca985f04fe28942408959129223e43c181d10b2a226441c85008faf09fc1cd83e7074a544431091128a03595c2448935065634da244d2933065120601889953082154cc2f827f144a120451f8783039a4b4444787d124fe266c9498a308903120417a8361004e00c44ca80190742467c05e98410aa6617c13f8a2509122494196883a89130e6c1d0809f1c5d12060138031132a00641d0919f017a61042a9957302ae617c13f85c90b6e)) (q (ReplayFast.packedGroup 6 0xba4194c86712de0ca44c3487b83ee0c6417348698b9616e437447fb90fe24bc4c1887b10d2219c4b781f703ea4b9444a87fb04a619f43a1873d12e622942d2897e914b15949d0487f90fe22522c8c67d0b212256433828890ff07d405882530e864b3a43dc6d910ce25bc3c481f703ea4b944b5835f06c2258c497898705ce0c6419889670de2188c38788cf107259a490a81cf12fe23ec2bc92ce90d3219c4b781f703ea06b41aa896b10d225fc43f836110f521fe433896f03aa24bc2b1930503ba23ea43dc1d5125d21a643381e50511219e0fb81f310ce605c4b3486790d2261c43383250506260cbd18623211d21a619a896310d20a0c4c14869903a25ac4c3828d10ce07dc35186232f464172433c867103a25ac2e581f70b7221a443d89630506260c19989872f46259c311828d0dd2422243dc33510d321a4949896290d320744b58363308e24ba433c1f70db2219c15f82e985d2258a433c867066a258a433c6e1130d20ee8038f85042e37ea40ec1f703ea4b923fdc789012e02d413c8973125e25ac3ecc36102b2159c10247d7936a5f5c49b47b78f0a5bfa3d8c0472f511afe31186be8e431db43b2984d06b11c763c195388def1a7caf346bf83a6190e34282f48bf734e4c0c92208b9b137426590b88b930b8c68f803f197116fe97f91f32d9225022dbcbd723162efa1d0c04700f50e7e89d83a1073e0fa4704459181765b5a272c6b7247512ee3c596fe891302f402294428903241c03689d6874f1afc6f386c31c3d01462fd8050874337fc1cfc3f107ee43fa1cec03723d90e6e26a84bf22350e4626884cf097644821b6ce6921c605fc7794309839a072c0e48ace85f7086473642f58f1235ba151c211202509fe9cd8dac84c715848c541278f165982091c6f710cd02ce0ea818e80631a1cbe39664804f158c93f40218ede1d2200cc0210032009c1ce839b00f2106c2df97a4804f0064184802680571b841949640804f00644ca8591004e00ac2aa856312a900ae4ac855d14cd009e00c89950042164413f8a25004e00ac1b69831124a2564533976905f6056c0e485810062272c43381290fb100c62c8892504fe2894c2b82f500620c6419889ab0dc25902018d85705ea00c42c8827f0b9216dc1cd83a10dd226ac1948e06806300c42c889ed29c248e41329302805728943c191af25a2074447c40278056009c44c8839003226542c8827f0942299c4aa81230dc202ca091c27f0b2200644ca8a671122231c51290c70632048c4d1956b15b20bd2091c27f0b2200644ca8a67113220e4244402b804200c4b3687d704fe164401082fb113220e4b36891d12a2056c015811b04c500ae2c8802105f6074444787d100320e6c1cf8185012e19f423e4027913220e4446887d112221dc00c899500420f9c2c8803104fe289401388e713da24f44f4878326f259b43ac871b0e3e2794278802b0dc212244c8402b918e21c4015827f144a0e44093402784fe1644010802705f61e0c44c8839111a21f444883e7006259b43eb895126f21d6438d871f02461b84131c4891341048e47788c710e200ac018827f144a0e441ce83a10e1a1c4427384e30bae045c08d804113420ea4949883d05ea203444d8323054617dc4e182a520cd009e446887d1122231c43888770032265401083e70b2200ac13f8a2507221bbc27884f50252009c479895914ce272c8ef93790c861d4438d8123024f1c3427384e30bee175c02092f48247164413f86d90dc226ac198983c804f09fc00c8995004e255409186e113464a4c39082f4824700644ca827f113220e44488871144a139c08d80b38912268a013c027112202cc270987081671b64512887130f21392013c02107ce289413f86ef1122231c3c1887709e21c342fb888d10fa13d40d185390e361d6c29b8643034e226441c924f10e200ac1c884e709c601042eb83a9107a226c0f681ef04c61204472401980420f9c2c8802b006209fc512802707220e6c00c839f074227744758a3f0e3a4e342aa966d146e207437780b3122e07448d7889110ee21c41d384f5129215f405e8123024e446c749803d01321e843cc87b7107a43b41d480a50bc2139a059c021005659b440e8a370b2228fc38e855504fe289405983a711220a1a1d3c02b006227740b2827f0dde164451f871d0aaa1e0c51285c90b6e0e8443b8871118e219c4de957f0dd2266c37090ef0e220b4c27340b3804200ac03c80e104fe59b451b86ef103a164451f871d0aaa1e0c1d0839f006227749c683e7144a0e6c1ce89490afa535c8a1911b1c36224402787b1118e17842eb870c80431644015803104fe0e741cf83a1016600844ee8a3f0e3a28844a4938d0aaa0e9a2dfc67530fd0086010867d30fd02ce01085bf10d202ca2dfc021005600c44ee81d70162402a010c591005609fc512839d074200844ff852f2cea2d943758309147e288448b962313790c262bd830880431644015827f004225644a4894511f207442df86590cea25743fd956e8b7f16444ac894504fe2894acc88930f86224446381d130aa0e741d085bf2cea4f542e645bf8eca00c449e872b04fe16444ac87832cae28943a386d90c4e1c32010c591005600c413f839d073e0e8401089dd0e3a28849c6855d074f15f41d38b65026226f428786f10eca00ac01889dd0e56) (q (ReplayFast.packedGroup 6 0x6940cd80e12c324e149d08253013e118433b88ac84af274c0ac893e8337066c12e80f103ee07cc12b8159068624fc47b8f591fc20a1412c895b042a086417a425783ee07d4972893b114a274a102c1f301e2097410282571ff91ea644f86eb1bdd1e8645487a0840b24840fb81f525ca1ea449d89d30f1622944ed867d04a6025c4a082050f1a246a456c1d3127a03c2418c93f0aca27ea3d4c57f124207dc0f9948b01e20dcc12a81f511d20a243c6867704a6025cb0c891b115a24740e681890f521f4408f8831062e4d249f08a050ade286c9258a08923b07dc0f9948b127e253c95e851b12bd22b63e7882f29b222b248dc5530e9623ae39488ea91d315fc49081f703e6522c0788373050a23a432c867d1236074c9a48833106e231c0d5811f061e0c5c18c87650eda4e842a987490db224742b2893d92b61a1cb5a491d946a431c522491b81e224fc50a89fb039a259a474c2850b7207cc2e081f5127922b69a4893e90870c5c2a993e08d13156445f425d84ba0a0c344480786c6246a3b0c93706c6262a344c5b903e617040fa8f511fb20864317904a84bb03c412a81f303ea0974456893f141e0734344828912ca28544fd86870aca32d497986130cb23d5412980f71bad1a2650d828503ea19dc1299619089a03c448680c50d4615fc474837303ee07a40f98783108626dc10086f11fae3f4c7ee8f3904b60cf414a86630bbe201c3b088a70d121a2c44d4843927e07dc0f992db0662264c1b18842915b09740fb81f525ca22b41b0895703a61e2c48e82850cee23ec129809701e203140f981f501da3d447ec87c3042a20d41c4491d84ba22b41b0835f126603c412a81f303ea0a244ad891d0cb2094c07b8fd91bae085c7a8491d81e21a1c4ab81d324ca0c844848936915b07d47a781f31fae16e42e08843043218bc81c484383ea1a8c142867704a640ecb0c844d0cc622b442181f51e9e07cc7eb801f002e247410c8dd5207201ecb9883e72a4e40da4b3c6872fc109760fb81f525ca27ac0fb81f525ca24ec12e89d301e2095414481f703ea4b940788907018a24ec0e6867704a6025c4b4825b040226d44b388370f8a039c48e821704360d947a68331131d25a6927882f12cf5f044f9425d83ee07d497289d301e20a144f7825d13b6259633e894084bb1a1c0e6856524e232d48c5888d043a09724b1c2cb1d9d258610080f092bb20dc1c04929906a22dc41b87c501e207d4b328929276d25660f98ffd1ef6086410b90e51be61adca4090e708a2432217dc1f31ffa0bec720495583e607d412986b72025254614297a2929b059cc13494981e2025c058986d121925160f989b2928303c412a81f519a6094a49ec25301ee18bc80146c39c7a05f475142978d86000c14b4935835e48d2497c0f1018a07d4129865927ea24bc49a8939924224da49ac1d927e124be49089c492531964a5c49258f56200c4c5492183ee07ccc0b491d83e607d47eb82171e9d246e94989a6923358b47fa49178c461ab2489c1f320052426198890183ee07cc96d48fd8642262a150c7870d0a4c74a1740f181e209ec15048f19ca628a472348df8f1a5e32150c0f104f20a84bd1864791be07cc3238ff291cb0b9c4c9464783e6191a46fc1f30c263fcc10e82231e810a8618c82a101e2237c1c281f304ee5e8cb4388e511e2248c48c86bf125523c63c48385039e5bfc3eb80bf14ae5aa4311867f05e9239646f80f1070a24345008a0f0f0e074498f8a1a8fbb07dc0f98fe71ebe086483c47d7818e5bfa150c0f104ee237c53782a1148203c42e38385004a111c50a918b0aca155c4ad936d14d10a86078827711e2237c07883850b220a844938a5314de28544ad80c70f1623944f7867d06c25b5c04b93848543164447888df01e20e1447288f90cfa5b5c04b88fb0542283c277c95706c227aa150c57f03a20a84500893f13a6031ca17815906de1ef43e187dd10ca224c08f94e9261e5bf41dd84ef0aa6144450293e10a190a860fb81f30fae0d84150894a8faf07dc0f989df054350bc3e18835242a0a843eb48fb921a241c1b088f691f307cc7bd8ffd04325e8c87248f38cfa094a478c27901e123be7fb90c504323dd2475c8eb14ca15744ab48eb8ac615544a948df81e209e446f48e7839e59a2442c8851195237e3c788de91cb07dc0fa835506ae06e43b796a891bf03c4989827b0b72170431881f3202621fe00f801710fd2256b4b8d991b2d21fe989807a8faf0c843eb4875862e0cda433c06d1c250e1606e869f2d510ba643a88e081e30ba41c2897f01e207d433b8253050a1fee9ad9618870b03c449782e910ce25bc0fa878b103a1e3433b896b04a6025cace85530ab21d2c394897a81e30ba41c2897f01e2154c5f8438581e2154c174832912e6155c4bd878d0cee1ca43a54329817619e4b6b40f185d20a1447d832912fe0e1404b886712de073c3c5859711261f0c0f9918b2d2a03c21c2c2e90cee5b5a194c57917e10ba6194892f05d24cd44bf42e990ce25bc3fd82e9070a462a166d0f91efe0b3482d42e983ee0ba21c2c7fb065224bcb9689730ac2156c4bf897b0f1e4bf2194c7fb03ee0bbc4b1811b103a25ac433896f12c60d940e589830f120ca41c288370faa4be42a987fb10ce25bc3a6867d12e622942af897f12f61e3cba842e98632) (ReplayFast.packedGroup 6 0x48437a86f32595066e07880c5004a611c18c819d0402489cb2382f6831303c447f89ad04ba2484492418790061eaa064d335004b00944a881872f4600960648189004a07cc0cd9002840b4a4c1444025819207dc0f98205004a3d647f0821920b9081606481f31d7e3aa410c8efa804b00940fb81f3126607d4972893b051a24dca45894f0b060324102834503120a0449f80f1050a256c3c4868706e60b046af87a9105d08160fb81f52062258c7a74189819207cc3459002819307dc01280c9126621a477040c98192062401281f3050a256c0cd8daf273a251c3c780f10b7207cc00b93130662211c4a189370c4a0e94b42419b83ee0b9c064878f029250c20c4d2930409009606481f703ea4b9407881f303120094483819b124e5e8c12c868b12260d8c47f977d120624ac10086232ff63f6a12cc0f1004a09640cdc025030f0a0c102402581921e3c2c381f50b7200940f98187012e254412880f301ee0d0c99c94311b5e28bc1dc820319e5061e142828101924e740fb81f525ca07cc00b825312a20bec2a9856d10221d0c0cd89fb1482276c51c97d706c220dc7fd96b30faa13840c342fb83ca24c20cdc019019207d44a8825305024e743c781f725ca172c2dc85c70b825bd417d819b267207dc3a182ee85f71e3c0f9801726720bec7fe881121ca086498d41898bfa062407085c10506197c34592bb12251a2e064878f10fd197e06481e703ea094c55896188bfb038410244ef83c260721a1c78f27810626070818904090976078825984aa0a22102c0c901e209540fa82890cee1fec129419b8336274c1b2898e83370d841b18992831303c406280c924f60c64949828303120d8c4d689210ec208049138805102e50acc08899e831307dc0fa92e52526062449089b4831307dc0fa92e5131e03c40f9820102363a8c1628ebc819307dc0fa92e5019206240cd89eb100e255a0cdc19b0312081406481f703ea4b944f7825912b5066e0c4828103ea03c4343819b04a6025c12e94eb11ee32d4149c623125509760c4828103ea094cb0c855311d658ca0cdc78701e21a1c0cd818906fa032432c867d25e6097412b894703064aba12ec19b03120a0407886870cb24bcc2a982510f0e15942ab892f11ed06260c480c9127e07dc0fa92e5141e066c1028a1501e209741298097052602d447d856329d50a4e0fa819b04ba094c0788687127e07cc4189619196a03dc309901284bb03c434386590cfa20c49794189840a0624064825d03ee07d497280f106e613bc2bf819b0f160a4c12986590cfa0d0c49d895b06821a1c31b86f112bd0d0e078836113de259c4ed429383ee07d497280c909de08140c480f105260d844f78687068623ec494898913e50d0e0fb81f525ca02d44ed85650642462a149c1f703ea4b94064818904ba24ec19d80f103ee07cc1008fe6840b0624064825d03ee07d497280f1050619dc142825311f6025cb0c820509de0a4c49d833b04020c844458833105e205c92782f90eba2362149c1cf089a03c4062836104020c844458833106e20bc40b87c510aa493ca1580e7285e23644f1848113be236c3ad97670d120a4a102c28503ea19dc1299619089a0a0c3518189019209740fb92e501e200940f98a0f127e274c19d836304023fb479d8663114e22bc8e087ed05363f8cbca84751fca3fa42ac9498831303240fb81f525ca06241a18205050626dc49f89d306c6264c1988901136d0d0e0c480c903ee07d497289eb12ae201c5074205831203240fb81f525ca08141a189ef142a09661b182588687062410280c904ba07dc0fa92e501e21a1c1a189d3067625944188cb50c261f721a1c0c903ee07d49728921136a4a4c3b04205927224fa0c4c1f5019207dc9728189127624dc1af8909126506260fa80c903ee4b941b08365136a24244c740c983ee07d49728189019208144da8937068626dc3c585fd0f1a19dc12980972b3a154c2ac874b0e5227122fec9b7114a25944dd434383ee07d497289b5126e05640cd80f105020a0c48189cd0f0e4ed42cb97e51cf6154c4e289bb0e5258ca149c43313cd096694989ac84af27ec1408914840b07cc4b08ffc8337074c0e881cd127e0a0447b40c98312272412e80f103ee07d497289eb0466255c0cd8205046a23d40f481f304a208047f08f3d200a0a54149828d0bbe269c0648dc701ee58644919293089a283c8fb83210d164942064c5df01e208040f48225006a479c3f187e70f32226c45480c9009e1a2c37a865f244e202c2fe420581e207cc1008e4e833703c40fa809704a6196433e8677147a29bc04f868712460a049c18a0e831307d407889210336283c4ab820512460a1453786870f12062404b82530cb24e0a0c4c189147a07dc0fa92e50fb227aa102c19b1242283c4ab8189147a07dc0fa92e513d6097407881f301c2027cb0c8e4f04a6096433b8a6f12525f5a0c4c1f703e6522c52e8583039607d497289eb02b203c433e8253012e02d449180c5031220dcb37878514e50626078837303ee07cc3ea81ab0312047c421419b924207dc0fa92e5040a055c12b819b0cfa094c04b80b5269220dc3e28343127623dc0af942f12a62ef44a5434382ae07dc0fa92e502b2056c48389e7285e2ef44ef419b83ee07d4972819b13b605644a3419b83ee07d497282570f16)))) (q (q (ReplayFast.packedGroup 6 0x18143018065005923ae3948746815302a407d48c58c0e5baa437c71309ce21bc46242e985d2048a00cc0192c5d23a600c963091cb0064bb848db80325cda456c0192f2d222e00c975290ff0064ba5416f803205ba43dc0192f3121a600c93f290b300649c7484380322ad2418c01925cd206e00c95c490170064afb4807803258a23fdc019238d1f7600c94ee8fb300649f347bf803250ea3d4c01928791e8600c943e8ef30064a13476180323a0a37ac01925451bce00c938a8d7f006496e46a7803239aa345c01924a5197e00c92428c8f00648d14637803246822fec019234900b600c802c8b9f00642e745cb8c4251122e3d27d26251646368853f097115e60a490128a7708648b944af8c465bda240c28f1a2e0874680439b9c9a0864731437f837626321a4c1cf0711009e0e68026868b0cb435f434189a20e6a19fc6f12c450ca63bd8778863b1e04aa742f788a62162160c1d324350a36063936884bb1e2cb1a42598da23bba12bc7292b4108d619994648467022cbca41f982665e720f4c16b095d036600c825501e203620ebc1cd25d506ae0e8962a83375a44ba741898d9234ca092c4d91e49048606d9616820b072cae740298f0a56b2012c1210aa604940cd878d004a19dc9178105266a2994391815f050a248c1418a0f039e03c4062818904ba07d41298097005203b43de887d12b214ea090c019020a066c012818904ba172c2e085b90b8e1e3433b922f2dea00a44ac81d6820b066c3c680250cee48bc0fa8253012e0a0c142802903f204142ab812127422432090c55703ea066c33b825305060494014802501e207dc0f981d127420484a45831d040226da082c125005206240cd878d004a19dc9178285050607d4129809703f21c8c0af857f0d4603c41b981e9122a27ec47680c503a24d2441b882f0f8a06ac40f80e7241e0d240358069128a041411987a10cc507e60788a09123e1e2c9c341d78052436c2dc8017108e37d20cdc02911f106262c88024824b07dc0fa92e50312241c01481250506274c0e781f90f8627cc41a832d2c1d04960fa81f725ca066c04b80f10312241c062802913de5144092419b83ee07d49728189120e00a407882530cb219dc4f786872d3a049609289d2831307dc0fa92e5004a06240fb81f525ca0a044e98025005226c49d040c9a0c63d7472c4029833603240128029016207d4129867d0cb20a1407081f725ca03c44ed825714820d7c343926510f626620cdc025266a00a40cd936d019202c40fa82530cb20a1414081d703ee4b942dc8235051a497cb0181db1b2219fc0f18647063209644f78a1506be26b212cd265141e0964504428d81e2294c5278a4b0d0e09662ab92f2846b07dc0fa92e501e21a34065823504b2283c0188a6484b3009407881f703e61e1c97993f50aa6155c8548a09138a499418c830e846b03c44f78a6f0f7e29a20edc0d32391066e00c81f5004a02c4129867d0b9616e42e385c123225bd42b9978e819303c40148281050a066c50a8687051a067c01280b103ea094c32c81f703e603243c393f5136e522c0978317140a286c375851b0d4d032601482810192283a0cdc0f103a6066c34381da8337009401480b1050a066c53741db86fe067c0128029016207d4129865903ee4b9407893f5266a067c07896651166493c12f837f03a606841b981f703e627ac4e48341025e0c5c3758636833715e40cb41218192283ca6d8a04805308d40cd802902421e3401280f103ea096416089b7040219dc1948253245e27ec504858102be0bdc502831d03b6283a18ec09701e203140e8855701da25243de8755249e23620edc52903b50bde0788201051a03140128373025250ac40d81ab03a24cd450742c1858204842e581f70b7207cc198812f062e1db437492c48583066c12c828d01e200a40fb81f30582080496d89b6858307dc0f981f51faa0cec7ef428d83ee07cc18c92db136e0c744724259805207dc0f9835f04b20c6496d831903ee0b9c47e4259846a03c40628259242a20dc3e293b70976025c03389550241096611a80f1024207d412c828d040219dc1298097276e0a4e0e787bd0f86493c41a88d90eaa0e22146c025266a272212cc02906be096212ec0c9147909660648909134d08d60cd802901e224341af88ff046a08044848902846b07dc0f9823506763f9a11ac1f303ea3f62014c1f703ea4b944f981f703ea4b94483819b13a6073c0908029065a0e2441b87c503f307d4078867704a6025c9db419b85060482014c0250f1a07dc0fa92e50b9600a42dc80170f061e144f589d303b614b4a0d9847157e0524294886909024a646d64189a66a27aa090c25d0242049607881f703ea4b9448389ef124226d440189f28243009412e8791157e09740c48121024a24844e6412581e207dc0f9828d04023cec16e8ebc824309740c480f103ee07cc2e081211242240c14682011e760b7c7f7923305263faa090c0f10d0e009412a825d03b21e44be2818927ba0dcc09081250f0224844e289bb0c46160439193e3238a272437781db0a522702092c0250f220764be2812112422742090c01901e203142e585c10b72171cb7a8025308e0c64146819b051a03c41b981f703d207cc0fa8201244e34747e98f3b1fca2014404823504660cfc0fd81f9072e205c0d582f9024a) (q (ReplayFast.packedGroup 6 0x2ad63c68746956330fc0938c7693f727ec16dc2db05b23c8253bca2b271129d60df81b1135610540a74a73a22e4d9c7804a718f064b54a164a6f8cae173a0e0c1b30382052a536c959246529ae96f943494d318144c78a0494cf1e0438a4a63a4ae195a530ca2d1e65297e301971c94b71ddc0e0850c94b345a470a83f72229295e3b686571455295630885ce86bb05a40e2810906b9294e4b19298886f10dc8e445058a0a123c0e24a5183220f8a527c6c70dd216c43814a4d931e082a14cc2990569292e515877c949314acbc34a4783220f7a522c3312711290e4a58210826b481c09a4a4189ba13847e54a3f89ba260a51ec98309c24b2251dc1130059162e2c586fd0b9d28e60d1828687d346541f48f8707de3e4a1f4c3f507d23e8251bc5b5096128d629e91fc9467042c94c4a31ac163c52517ce311c7211447194a2d89ae1364269912e87c323141f04a2b8dfe1bec2e74a298c6e0712513c88b0a9f05bc2a746518ca21df2512c7810f063232511cf8f1d6613747df4a15980a0c7c625450580c21412383ca150e0e43ec38490f28e0f1c1c38590f49443563c72f4a1ba3925c7c6fe4a15a126423c382908c9427473c91d4a0f804a1e34421874694171834c2c4a0993de1ba2503d6210af9281610888690c8e0712500c1b913e127fe0c6818b038927ee16d8eae93eb1eb420d49d993b243a24f9d0d51be60fb486449f18362064a4f7c73d0d8d27b60a1813d12c927ae0a189e9827a07124f3c13f028a07123acc869038913c607c80f30389068e448888d10ee21f427884f30eb2068c29c49e5837206fc08949e386ee0aac4b2802c93c318dc8f749df8b76092a16dc2d705b63ed24eec03b2ff124ee49d87aa935b1bc44d649c193823eb24edc34d04a527661718ef293af0b8c87a49d3a442180431941ed83d607b47a049d18d6a56da4e7c651089527360e78a8a90bf18fc42f49cbada20e224cfc3210402267a1a9c353049527263948172938f18ccb8d895906ee092a49ec0811279271635b8634927724ec292851d17d9270e07a81c493833b6c17182cb210526fe7d7817f1c8d26f678c8fad059641d24ddce53042a397a4dbc16d02d200b24dac519178914162828bcc9367024c22449b1962e567a4d7c133022526b6100832523090a4e190820105251e863d080fa935706c49ca49a786f204bc0e249a39a76589a4d0c78303a201b473940d183ba03440e2499f845a5b1c90a499dae9e4f22398c43d0e625d5424e499b86624a72338c2a50ce1192e95b864b08f926665ed814c8b471e3c2ba85a2932b0cb4ab0499383c204c4b1f499181b209d24c7c05f00b607124c6c1b924aa464434b849a9317044436a8cd693134b6c4c3d567096926160cc850c8b1b0dec1bc858d051d260e4c189851e52136c7814985898613147864983acd63cca4c0c091038925fe063868527d51266380813b1536602c01687a102da07120c8c191093123160c888c492470644491497d83225c6206ac19101a925ee0c895a492f306448354977832260824bac191303d25ce0c88cf292e30644be9496f83225e424b6c19129f925ae0c8967092d30644b8a4967832253ea316c1910c5925960c895e292c70644b8b46c783221b1a4b0c1912be9257e0c8933292b706448c74959832254724aac1912501254e0c88d348d9f0644367410b8322042a4a8c19117d5253e0c892d691bb064446e46a783221a9a4a5c191254125260c8921e8efb06443be41c5832207124a3c1670ae64d7a4a2c1cb06ca5c240824943865a1484a594941832212641f0493f82fa42da49ed309007651d249dcbd70a362f4a2c6cc1304022e2a0c8cd11127624f40c8893f1aa906464a08ce11b0e163422681911afa250c8d693590c7a359a4a1c44d0b1a4c243f388a90bbe33bc9ac8d250c7a4cfc6a749418322355c6be493f832249a46be493d832235f49e58d55127733e42658d731ab213846c649398a42145c5f649378832180c317493584ca094a499c5b50c5d24c623a9518925f09ec94a492b8c061062494d3730ee309ec96647698b7a1ba22c6cd111a960b7467c458998c6144c63645878c0a18c214bc33b052d06f635b92ba836b52c464541918322154c3b88769286d06462a987710ed21d2c3a485871ab216240da81bd290a06422c4cd73098635522c3c58d0b12161c493c5630aaa2d2a2c6c58d1ace113c6aa89270b1a359c22b948519c116366a6858c924f16346c384551acd16362c4858d24ae46244938d5d08c2336a493c45b08ba33a22c3c5870b1252ac5a6855b16bd249629092d08ec70c5418b8331056d1c861d983b1002216c41f044819a121202338c32f0e4257541898763126919ae33586710b9d248e04881432da52486aa994088df334ec15c41358df204d4284491f87c637f248ec7292aa9246e3c386ac922b031447a49138aca4eaa39ac63702991266030950a81a7371424c80d32c061d9c205943081a7034c6e284992f72125a2a6c09f24610d660b887350a9a12d41ac490d99921124328874a92130754958818e920f036c01648d38662234a481c167120315ccc1348ff8032091c66585ce8bfb02dc05585fc91fb1b2447dd569253523e6aa991b52e3d23de0ad81cd2f9923d60e893168df3141ca0486f905691fe613d94b4878b1fe41e248ed8b82) (ReplayFast.packedGroup 6 0x2f2a837caa323162ab2807c219201d41961629064a023404489982191f2d41ae76e8f80a0cf38c48f3505d8e7a1cdc525505b99e246d273fc45d1cfd22e67d78f1b2292412445c9170a0ab056c29b41af836e06ba77fc7f904a51a5e24b974f0d2e5392776c0bb131939960b7855094af0b7414d489d913a554a51fc77514ad04260848e64947b11e424d980e930728f44c184df147d395622f8e5494633bb47b982cb20a928be5178a3108b2117c77f50518ca2110a81dcbd7024e2efa81cd5210b863bf281bc54716c940c6b0386cb19a704340848cd30565409e3d586270c462f627c1d6891f05401e32884489fd73e2ca358e469eeb55347f58f749afb1e446be5005ab861b1a328c64d0ca13ff629e84b29fef453c2298e909feb39d422b91029fcb444c7f2914a9fe334f4a4d869b03b5126624c81f7291533e624b8495283206c40df91088d5f1abc67c4fef899a3c62718c0431c613fb6313862518dd3faeaa694ff09ba461a525c37914953a2e8718e8b02fa3c6a7f2c4531d193f8e0b7857c9cc315847304fdfaaa6105a7eec7812fb121261a688490571192e2dd85b30b86192a7edc6ff26e933ce01e8cf29c6300ec01f8e309fab3f54a5a4fd999e25deca5a4fd79e323a240be90e08daf126c3ba876f0dae1f727ead77b23f928d623e8a35090524ce2de89328987130c8bd4fd3896a0b9a7d3d0cb1b9e3df2520ca2d1b9e5c4c5208eba848b07d40889483048a00b20d9c1b3031d3e86312862716c53e1e8878dcf1f593e163ee849a9f0731ec3118c789eeb44cc26f912a9ed72d3c3118b509eb30724c2e4b298c462ca27aacc391df7188c61b4edd9df60b741628edc9df741741658efa9e9f3d6c75582c71ef11e9e46087a729313d3616f8dce835f06bc0c743e987460fa249fc2dd127d23de2ac88f68ec704bc3b1402b8a2e00aa43dc02510f53d1e36586f88153033405445cb8f02172a474c02511d134d6024955c8e631a5c398499b8d96534a099c13326f92496097899a8e5b1e0c492466b804a19aa2e3c5270b8d1b4e3698d3483d31cb40f44f3f8a7a119c2d98449004616d425b4f3d804a173a4a5c1ff129510c61cb84309e7300dc7c1472f82d21cba799c781265d3cbea9994088f635ed43d84f298aca32d2792c39725e12a6e3808a9a9e2b0754b7447fb83ee1fea3bcd5bf0ef1202e012880a9e0f46d4aa94f0596fe08046034f0381be0712509c44d14253bbe92c91689dc760248594a61899e2982516cee3145a3c1a773c1d5258e2782771d1232252137c7824e939d263b8c2609098907f34ec41f4ee1a906091cad746bf804a1afa76dd7f318ad248e04689229d9f0cc49104a6189aa2982750d7f518ad3a4e25e84d71dcd3a164fd944a9d0743a486484e11de539f684b8ee509c242d25f5cbeb1f59379e3658de69cf70b7c1648f629cef45247458453222129ae53586329ce739cc6c3832b18ad39ce6c38bc09cd7361c581832b166d28fe2638a3f2241285636a956924cd2166adf88588637285418d95f29cd342cc84b845b215d399608681c49cc3444478d84e122e12c5659b83251629396672c8e6117920d8c6114e61a9e60d945dc4e59966653cc5924e4f85560d52726d6db22c939163a688eb0af93906b0a87aa9c7f147c2908c4a94df170c3298abf0ef91afe35f8a6e927b116449e4e3b971e080460b4e398122092a719cb850402303a715c6ef2fb928f69648a3d25ee260a70fc10b12f1383ea4182ee9c13384488883f922d937ee35f877c8b17162c3be4df9aada0ac26fbcf5f1f563e8c7a881071ef50346ac981dd131e034491f4df58f1a1d2a6f4cffd1ef6085c6f94de78d92044a6f0c093088937564c7923e9b971b241774dc78c56173a6d9c6f1102e231c17c82c90e2136663c186e12b7a24926cbc6c717613636aa9841a9b0f0c9c19687aa9aff1cac55a4d7d8e521df26bcc76f0e9527de4fb8dca9ae735cc6bc8f81044237e26bcc223044e36d26b9d08f1ed208946f4449986f212626b7c10b096d1efe0b487be9adb08546864d69934e024c3df4d67aaa6606a6afd6cb19713576a3b91e69ab308548044d5783fe08344a5c28f129534266a88d0904050f76a8783dc93d33c647d6916922ca5a048a347a983ba03d43d489e89aab231452843ddaaa650d41ee4d4f872e3cba490c92129150186030814c9a9b433c77d84e121f50f4e1f98db687a30f441e98a268a9705bc2a54d4b9efe37dc11290f69a6f12d42df4d3586a2043415c4d3386f2191c01681c5021a0c5a696c16f136534960118d2291af0ae417340cb8196235a68ec2ef20160ae268bc20126490a961528a449937249c64d855d1699249e2b089269a23106c46295de9a1311746bc4cd798e6335c63d4d0187ea35fa67cc9692e3a173a679c0411c5533a67f88f6b0432427a670c21d04463cfa1cdc39b1c7d336e2f7947e99af146c63b4cd386ee07124d7c2a7135d2c5e8cc8b1699931e3435d876f1b6532e63b5877b0d750186030813107c9322e3b28d2c98ff11ac91e4c13812605bc2254c11a27e44541f5917287e33e647d683f11b6d230e461870e980b0cb463f4bf18c6e053a5f5d5491f15267e5c38c3f18ee267c6084bcd97c652cc5e04051872a01425b9ce1504423eca5a5ce6508b2414258bc7ab065a5e8255fc6010e05))) (q (ReplayFast.packedGroup 6 0x3adc1708fce97ab2f547c54ebfa07e4184881810722190b2e75f82ca9d532dac5d48aa710062f92165cedd05963aa275fcedd05ba39ea75ecba717b22f5c5528b69204e470a165c2cb04323f82754cebf04323aa273dc2c51483086475e47a99cf63f2c1629086837b06f41649824837b420c1628fc481ab009406a83e70f520cc40a181490c6a06f403a827901ea01c44d389b12aa6606424c8d3301263fc20dec0d507ce1ea41998635029204f41988025051226c4c0c81bd13b217b4a8d866f148106f61f3863503791ea606a83e7004a05243d4863513623b6c17296490e6e1cf400c8d0111893b6e0a487a9049e3b6a82ec76d0eea1ddc2c54d019aa234046ba49b38c9226ca669ccd305691ea63d483369e5f50643d691488f5303541f38277066a18d4a2a8149221606f681387ab0a46459a06ac1bd01aa0ccc0a1813d06620de401282510632342403a80f500e21ea44d387d902ae19f43378e0f0afa34b473b8c7b187e31dc59c836525d934260128319051219ec33e866f1456383c4ec951b148343f482e40d5837a0cc406a4a099c923e3c2298fa481ab06f41bc802504a2342409e80770286052403c8073051221ec33e8f2f05fe09b413589a702de15f406a8a410bda2822520d5911481035673b80d525953cbe0a1807704a201cc43d80790512052409e824f06324b5c79789d90bda1ba4a8d86fb062d3cbe12890fb2d9e24e433d866f1e5d43ee5838bc12fb62f8a684c3330379297e69d82b6933f45243d6874e837b297c0de83350292050c09e8067004a093c12890fb00ea09e407a80710cfa3b6c3a1866f1a123e0c4cf50fb94be06f419a8149028604f415d8025049e0944144837b1db619f42f6874311d21cdc337873d0b16252464292d71cee3e1a76dc2ef097616fa707cbcf17ae098c5df4d099cee34b468481c494bf0cdc0de828104ee18d4a2a910b17b22e9c3d58b6910062a924d1c4c5223112ee4d19482837b019c127831925aa0cdc09e80770286052403c807305764b241448e0f1f0e43ec2f381bd2b72297c13a8ae7017e19f476d96ff0f6e12ec3c48cb0a1f70a2487d8e0f84a221ec012824f089a4b5c73b857d2a2a05bcb1087431c1d4b5e324921701aa1bda87dc2bb21f63e1a96ac14925aa06f4499833517624ad44ec893930254b560a4827728aa43ecb6a510b93b217b4a8d910a9b97589c6e584b6a5971134bd5857d1ced27664ec90cf1f6a0b8475752c9a6461eb420b52c395860d845474c3598a630d45a651e583fe0a3c0c6818b131e44760c6818b12f519868f28660939308344a5872b03fe0a3c106820b149a252c00d801d13913cde11082271f8d3c2679b911d1e4e132478452bd8c7a0a4295cc88b0aa14abe0dc81c31aa94a8e2c5852e963b4a0cb704b15962a0cb41908b1ca54310f45155269993e147464b51c78f0654d48a1c7830e1925a6098896892a325448e39142921349a448452918cbe1d1a941ca2b24414a063019340a4ff30fc56a8c7b18e600ac5e7504da07e55948265269816e02ac31b929ca4b3158ca59431b863649624c0c08d130149663d58ba706462efa8a1c951228549561f18a51003605ca929ceff08f949468b084cb1e3d48c68e4910501b60f8a09cc1392461492686490d708a2439a921c63f052148c606d961ea457023c22451e5a3ca0ea2862c0250f1a4312913c08f0389487e3b68610a43706e4032521184f6554a907c2b92906600210dc8d9043603ba860c9650179428e85190c08523177c14891e6a3e7258c2584ae795ce2b9428b8af0a3af46bc05e51c7848e173a8d7c08b0492195a8d6c01107c54696623832d191d468e7c28446a3432bec5bd836117051626195858895cf14842898ae6927324e43d54ee39dc6425a8ccd47301f544ee00e913a966304c42c586af0eea5dac5985195945608249105193949e1df23cac1df0f2a48d28c7c13128125c7410851898c0629428c3cd8718960cac5df51859ee6373c84f51818c060e7a299c5330f4d45f64ac85cea2af17ac966515194560c528a4c69f01ba09d28a1d3c30b9d44fe3be88c50e0544ee00d8173131d0c461889294925724ac95d4987930e520a44ec89d083d44e608482b8a26f554c20c4f079e0e4b0a899d0b11bd608947b64f779ff23dda895c98f26e5448e8ee87ad0a0e1424306955ea2435e7c1059553041a04e4b8e511b82120ada885d6c320ee0b741638f5ea20f46047fd51058fba1252880d669071258046584d839aa2080c22f8d8294c329845165011899e134480850ff918e0c722a1c48308fa150c4e750fd84da0c5a87dd30b21db135c83b50db9896188c6244bd587ea3ec2018cbd5179e2efc5b48bd900622f4237cc6f92c4d416682c82cb1de543667d584cb1d5d14ee29d901ca19f0b7cb1e49d993b23dea846c6bb2522579a73fce7f1feb5a94b504e7f9d9a42348674e779cee39fc7fa50d5897e136475850cfad7a3b3252ac76104ea090c5158a54a18f00643b08610a18b19dc40386baa17b45b480c82191f5d42e610c901ea16f134c2688f20a1335ec431187f31196299a84acc0b18ca317c1748c22a1273edc75984cd1f89423e80f821922e94236b5d96d8a0ef3b1478e82191d5d41268ae90492292041c83b5089ac1a1aea837d08920de462c0638bc2a11341bcb7f8bc911ea) (q (ReplayFast.packedGroup 6 0x9dc68488d1066614bcb3a820d02820f5cba6804b144e39dc3698f831dba4b8a692c28904da32da068c2811a62034465b458b8e7a1cdc3a1866f0bda009469293550a5e0cd42c588e90511349699c81e3254521d6018873d0e6e1d0c337867d0bda546c06a802504a2106c107887512de006437286c50d9232dc1ba82771a1227bc246854911a20ccc36982cb25c532de6f7833692df182c462896f196d21d601287370bda1cf4337820f04a20a04b2d924d118a006437286c510e934261ba8277200932ae6e68d448a2b148c28a8caa8da71eac75490fd180107a625892991a4a55f20cac94b003100c606a803103d20654369839f0c6a27063d690128da706544e0926304ee0a040f480311d3636b22d7d05d0a1506560188e9b1a12051c0f48635032a03542d7859b0a521b4c6fe89c106ea421c6d8c259255e35542a0896a8da716bc29481950b36051c0f486350a2200c474d80d513820dd46d895910da6404a6d8d0270f562f645b48ba722162f4a4e0c0311d360cda2d7c1e90c6a065406a85af138237f22d7c1950e8219f40a381e90c6a00c474d80d5049e0c642d782811b5b276475e45af9c1e56443d48e970b5e1b4a0f4c0311d3607a4684c277066d018603084188d43437473841e99efe14b40f446319eca3cec10f8db083d300c474d80d504a20cdc1ba838b0a5607a405981b902ce25ac7fa8dad044a085c78492951d9907a674d8031066e0e341ba81950e76413c0ca867d0afa1cec337825101aa00c474d804b0a560cdc1c6838b06ea009420d88c5003218c41e7816f12e6123cbb0849303d2294a318c9c90d421b3413f41e5825e18c2018c0d5006207940ca9129073e18d44e0c0250cf619bc39d874121e1079601880d5025e0794318c1e1029907960f282771d3604bc13c91291a11079619986310062035414481e5025e0532318c031225203544e0925d0bce4604318525d938203548f9cdfd1537554c80949c1a25218d41278e9b00622a6c89480d50632321481d89c12996404a018c03123e614a40ca859b0b3a44a431a8379004a19ec337873b0ada28ac3be826d04de25ac73f51f3a25200c413c852f027609dc31a8e9b01aa34244ec8dfd204e13e47844031a25247cc29791ff032a44a48f9852f0b3a18d474d80d5004a094402582890f42371400e83df1bfa196433e856d13b200c28f9c529066644a474d80d5049e47ca350c73b12ea231435051f38c6a144418c91f32aa613e474b51f39bfa2d943d4912fab2240ea894c0d512563a6c06a81412252179c966912ea253035420d8e9b032a009433d866f0e761d0410791291cfd45fea4587a923b92a6e54d835523b93c3616e82df1e1944be74b9129804a093c3d49435062e1bec00c4e9b866a3a6a88ccf8b2012085c6ff510b8f0226b287cd18b1c7d43c61079012a19b30ec636836116c13a6e74d824f219a0bbc31a8331097639fa866ce9b01aa093c31a82ef1b7e12ec84150879b5a3c241fc8a729d373a6c7bfc0d5125724ac210420f8f5a083c5254e9b9d360354127825105de0cc40ea84bb27fe34746d689331efd420e7bf8daca0cb0e4c1cc910c9d37065406a824f0cf619bc39d87411d360a241bd833105de12ec6d68f7f209f256495d4f7f9fea08947844e9b804a09e40f18a4b028e0bbc4e484bb1d2f36b476682171fe9352e26a91709347421c2b0855518a10d460e283512235267e27c91f289871ca4c11439182fa3a6a0cac24f032a420c3d48982832b065417785a12b220e44296863487233dd42969026859b3dfc6e790cc837b267c1444195a09e0b346a5824f032a1ea41c881bd09b6268a0dec391098644a20cace9704a206f477c81d5032a059c33e84d1a1fa2f842aa8be2837b06f426784d120ca3e5a865c275051122f645e9668a09f093c8414e979d2e133c26890d29d2f43d426d90ca8e93477419b46118262142c1a0c7650e910b3612881971a960d04878824f04a20c6430890830f520b3474b8fbf8a421eaa74bce97209e3efc8c194b32102225c19d87e910520d9a308c24f1a960d041aa90f10c22420c72c43559a76589c1aa4341b05a0d0489784bd22fd43c687890f909aa43326a5c24f04a2065c4c190830f5256446a58ef99df215842b1867d160d3be658785670cfa2f8a6a5c24f1306420c3d483552b2209440cb861101aa196477c8d4b22162eea1aac35706aa1b44ab4510b8a22598c31187aaa1070cc484182ee9df35f7c77c4d4b828219ec3378d4b09760bbc19b4d4b804a0cc451587a925ca0c5c72c92971a95421eabc8c52a023188c3544c9b8c4648a22adcc9b0ab6159c5af4a1b99821b4a308c3350c211d263b687750b15184613b838d05020e2c1ba80d5004a094433e90870f560ccc75486110cf619bc3a4876d0ede1c9432f872921fa442c80895531392293420e82c32322286c75e510b8c6a180c95a925d127260b287ec5610ab62fca308c27706660e341c5802504a2065c4c1867b0e9227243b6876f0cbe1ca4c1192b509f218d430850fb856a04ac0a647a98f52589a808d01113ed421e199824f210d40468088c00a10f5644841c4bb13051ea669d9266859b1ea416646d3841a2934369894a9fc3043cb5f4f4b9b863f3c10f8f4a9f97027c0754f59954e2f945ee8f59160d22f645e86a881ab052498880d49db7) (ReplayFast.packedGroup 6 0xa5e1628296915b00944564d998a423662282c7770a0929c62928a70a44f41248714f37a15e3cdc70851958d021a0c44d50d385e20fea745c69f086e0f3e1e790d2820f40cc853908b2156041c8294d9b9b360894746436d86da3a2a8b5cf6d1b9e425a85bd08b1cbe429c85792b9215527064e0841aa0b7416c8a4505d856a0acc086928c9eb31e3c2b697509df326cc91397aa9cc301cc43d4d579962049c6374021804239840188fbd06ea1e4413b8251032e1cecb62904f0666355c8094e618042009412881d512124b1c9ff8d7380ee2c26039802c94c31d9482e4a2d83a22a8a1fdce850e0e1eaa010c02127720fec56c4707ac72455cb1d4021a77200847428289049e1c1c33d866f2772008417886590f563be451680672f6a102c03994191cfa46547ac8d871cc22f22516c511256245ac9468d731cb25adc5dd470785124ee4010815100e63a14010815100ce19ec33782f10f564654516945b2e7e1c1ca0c90b72c724bb47ac818122ae2c249754a2d9df22984516519586f600943a0873b1616290c8278b171fe5460e2b29834a2d74b34b4751578e121c2c8ba4937926e1082874c66f0cf6465400c4fdd83a2568a5d5d28d05712db606c8288961704bc5158a4b04da0c52584cb03162251345844aa9a16a138484b4a1f82120ac21fdcfbd06660fea107c20f143e56ac75943fb9f7a1e4401881df04ee27241fd8149081e404a1fdcfbd21d209dc12881df0f2219bc1ba8025006217bc4ec83fb0262510c20386ae87f727241fd945b12725a621fdc6590f563f7475483fb00ce5b5428d8b0b17562fbc5b68aa9039a5efa1fdc9f707f62252874c3351f7b19f47de90d5a6e200c2863c0152ca542de78c8f210e0a3c727dec0210a5a4c440104ebba1aa3ef42608ebaa0df070c3bd91c8804300c401090198bde19f41d843cd879a1a6c24a4fef93b243a43d5402180420a22691c5210a2e325a4ebcfaf2032085c70848b9a83a571a408d16b1fde456a107cef713ae3df2010c2550cfa093c12880310bde083c0cb88110042100ca0c884700262764691918280432044128820f049e065c01082550cde19f4018906f242e4b2c45c506f866e455c17f92e52b221eac8748bbb0c46459c4b7d8031e392046128820f004a093c0cb82550cde19f401885ef05de2044a4a84032832431c423852b0026005425a8d23260e22e42a4855a9023008412a83311022485cc0690b7117120468ab87ad2e89083e1bd866f04a2009401885ef0aa61d0439d904f041e0cdc5158a4b1a4a1d84136869f055e20442089012902327643d59601063243a48098067008e050c039906f10f63962107c74106f61cec8278031004a17bc107841108062044863801107cb290c809420f80620bbc337867d049e0944012874106f61cec82785ef2d8a2044ba28011041e25bc8a495af0c220f9297ad1c9092e1a6c1f15179a2f2137c2628f168743015c1d050e9a1c2439438290e8a5e306e46968496a5db45c4382916ca5d729ec2b28aac9e0746d4aa98f02a1df130426c90eea18f19bc5158dbf0552431a92ed25d007200fc723525d9d5e00ec71a436da4ba0db2974ceaf1f5613347da52e7a2f245742668f1aa3073be445c51799e42458c26391709e573cac8c184cd22f109c6138820aa5bb08948ba52d79c1a3eac112915ea5ab4b0c56952b98306535279ccf39066d304e0dc849b1825434e483849a9de33bc417190d2a10f05bc95c4a2da10e28b221bc02d120e10da965c9d91df14aee303949a98e331dc63c8c7b187e0d1463852af804a340c46d45af8f1e12dc2d74a47a9f2291a951d13b247d376e1f58ddaa52f3c0478e83f91b4d21fe43f940499f352d467c525d8302060c71a51f38e6e29b28c0c7370e7a29b289ac7370e7a18b24f8c49b131a27c2094c6f10a3604a427b94cf0e39416682c82dd058a3b5a1fdc51b07f544a67798ed11dae3c4c0838f16a21738d42298f12a1fb12c42df4fdd8f562dbc5878bf717c63f7455650f18f061c4286ed5fd0de5421e79584e123051a8635090d2a05f1fec1558336a00b12d41774f7f815602dc0164f3b815602dc79d4f658e6e1cf437281949e77075439a4bb5a00a1ba2493cbb5177e0d84582455b924e156a79cca2b196d3c0e24b849501b65ab24c7c98f060a3c0a164c2c705923c82766c1b90362063a75fc6210d523af689a8a6687f72c2c04f8aa887ef57e41fb83f507f637fa1fbd11307ee384a1a8c30106060d441bf81c4910b1e0431188850e1d3a6e1dd94e89c5338a410b902e9ce3089410c8dd29c1f020479c4def858e3aba6e6d0e51be608947bd4dad8bce161a6c6c20115393476246841a9a134ffc68e490781ae241a58fc05b0935289e5e08b2d06c63082495ce1711a3085c80f48a386be2c7a41fd175222e0fe470b458ba59a3632010c7670041035641f926681a31d94451403181aa162c49580310bda0094128867d0cde1d0c39b873d01a20dd4140827714da47cc2cf86d911a239347c18c7918f631dcb7c8ad491a32cc464240d1806217b4a8d80d511a21b1437285bd04a232fc4f780d11a492346018873d0b161cdc06a892b004a00644a58635202521d60be8eb68da7373c75f458b80621cf439b87430cfa17b4a8d80d5004a094465f8a6d10ea162c37481990b7a1b244f780d11a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc436c86350282052418c851103ba24f42948dc504a6473c91d8f83148e37f463d8c3f2dce2ce249ec281050a03344729773006218d40a481dd04a603ec92f8a13262e5e4c80948e58cfa4e7405a80cd0292077413c828104a64984142852f1a6203ec65f88e506620b9406782851a6218d494d919b0b760a8a472c3370ed237544a0948b16ca56d4a8d8a350b6623922e4c4ab2c41033614280cd07bb406401840cd927e17241ee81411e063dd40a481dd02823c0c07d80cd050a14a46e2863501c23e849998fb11d1a3c748ba90db127a137c8a58d0722d93e86a8184b521b53dd6142893f1f0617241ee814903ba371407d825314260ec42d885b30b6a466c94d834f0f1e22b249fd39d0b91178e7d08b450c462d0a2e4c281050a0c6428885c904a2093c6a682850c6a03846ab8e8d1e3a45d48258fb10bc6489a2e4c3dd028224fc2e48f03812e4e7c10184f0927f02d42e4c2810632144478182850c6a03846ab8e8d1e3a45cc7d8917502fa176c2e4893e9e070a1418c8d4d8c6a355c87243dd829206e41ee81dd050a46621eec279268e06e40ee81bb07ba0424142863502923534198884904a612ec9cf90829b6304e4bb7820c9a9b0f7414094cb050a15e631a857887bb480c14286351a9a0f749a381bb0372077413c828105de564419b9027033614bc7ba859b0d2e36c4784419ba916554c7819037033535369a381b9029207749cf80fa87bb09e41428635268e480c8978529273e05241428635050209341779591066e409c1ee8d4d1bfa4b94493512fa73e052418c8511050a14bc14082ef225d480e0dc8149240546668cc8030a68f06e40a481dd016a03ea2e4c00d0b91278e142935b05f637847c18743247523e607a945703e601c43ec88f904221eb42de860d1ade143a47cd45703e601e40ee91eb268e04244f188f8a69b3b9484b84cb215535be0ee87d91add4d1ebdb91eaa67f1b9439c873f227d4cee39b873d227d4cde0f9806300594cce70a8fb3044a45ca6efc74d25ca377a897d12f1bfa13e4ac887ab21b618845e58a8917ed3bae14286348b9b42742e68eeaa65f559c29747698b621da20ebc56303ad1106220857ca65317c4a8d532794c2143a991c6cb20b94c7eae88d32983f307c595531d87da3c3a5fac76b17e92f4e228885e974f133470649ad8f56409c5d38bd316d224ec4d6531b87ee51841cf49ad944a26b2696d49b1fe216ec2e08d2ca6330504278522780fe24fa835d227191d403610a900c9cdf3b74bfb906a9bc315146f04b4b969639ba523cd31249a291a98bc6351bfa31c2981c1bb037204244cd4def829e04c40978b171d0a37ba97fcd5721614bf601286f2a5ef1d3c67891489fa317547e685db1f9d17562ec85d50ba63f42976cbcb23162fda975c63f052d4ae66058201170526d64da8bbe9aaf355c0938feca4131884b7b50dba2ea457c2668f1c9fdb3fb486d4d57a44e48246ab52278c4e188c646521b8ed61dcc3a34defa04e24ec85f47bfa0b23d7c6f78f7a82db05b43df52098c4a323a89bd5ff166d044e0df8113120d39962a8921b1cc9263e9bb91369033210c40c4647a4120c0cbbd4317804a191c4c78316a43f0b3c06452118d7219426c6cd8d156d47ce55c8201154147562a38444a1eb1d1c90f92909d1f3a3c78f817d21cd3cd6908841a9c6f3cd422f8e369c5b3b2c22f8e2c826b502409a50eb9d9a4a7a85bc3cb22093ef655194b315592cbe59b8b330a362cba77bc08501bd3b0e4b1913e99cb33945bf4eb1805a35f60398734832b1cf439b866f0bda29dc94186cb0329349625e8eb0947721a451d4a2d945a2f22655c1cf2872039a2a4c14905e107a60ac834a80434a1c05940198cfa00842a481e905060e3401892b90bde09dc1ba8251004a211c00880470e861cdc8f9819729ce34943728cab003134963a186e90b7a1b2491f8c010ab64a1c8ea41e98a9200840f486770bda093c0188289108e1cdc39e804726f634946be8e7791d209d2692c28906f6546c0cc8d250ef9369676182171b492eae87a90eb099a3bda2a4c0210a920a0c01884110bde103c13b884700220cccb4945498cee1522585c55b1801152601081e90bda546c296852b04a2093c01882890806211c3a1866f0e6e065ca0c8013002a111c42685490ab6489c82c8fae83d3008433b8fbc804319f40104107836206fc0a740218cee07a45858107004a008439b8ad90e7a1b94144801906f625644628416961717bc423807702a107a6083824f004a19dc01081e90bda1044423866f1afa1b9417392b1002a4a0c5d541e98a56041c128824f004a00842f687430cde1cdc56c873d1afa1b940cb8289161645243b081e9242e152473b8c19216d4b2e10e8fb0a26705f47574cab918a5d124f2d13313ca384c1118db693cb089c1108fb0820f19f408346c584ea27944c84107a57217b412787430dd21b2436286cb0cee2b6439e938905122c5c1bd86c70d3e32ac15e8106a57319dc0104f85811e3e12957c5210a2e2d6a8abce111f5e08948b64f65a2ae58da6d9d4a1255d35f60f98f64909302444244b138f0e4c9a06dc0db162509c602d82709ad30dd46be4a6983e629a2502c1f31409293e3b28a4e878b0e541e24a6f8c9e29ba18fc31f1b65278e0ee8d68921b07dc4f148ff8116243240ec81d11fd) (ReplayFast.packedGroup 6 0x29e2808a2f09c2487a03cc28500f203d417d40798152029c6ba81dd0ed6474c17d80790336340403a96cb28c6486a0cdc28f06f20dec2c685211c7502a617d8285015203d603c8634816b04ac0a740a984f202a417d8079016a066c07a80a7136202d417d80f701520a0403c807500e2029c0ee8285029e234c0db812b02624aec69e8a511fe216f42e08bf1086e10fc1789741127e4cec2ad912d18323e0c86140f585f601e405480b501ea066ea3182f081eb029c17d807500f202a405a828103ba03d40128bf10046053c46981312dc22134749909a81eb02a407a80b482db0c3c7ed938881eb029c0ee814f026234dc17640b5850202d405482fb00f201c405381dd029e04c407a876928c60f8c4d840f585f602a407a40b5850202a417d80b501ea029c0ee814f025e01e418d8131050a40c4ba089ad190a28c4774811b0bc503d603c80a703ba0a14ba08dee816b03d417d40a985f601e40548bdb016a09e403a96cb076e16cc2dc832902da066a054c2fb01ee0a1401882fb027a029c0ee8279015226c407a81c5004a05b41bf80792a6216c403c8d3d2a62545c2dd85bd1ade1842054c0a904f20a1401882fb00f201d40388329004a05bc0b6835306ff094c0dc837e86a7029c13c83352e820a14018835305ca094c7ea8a132caa31c21a9c5bf0e9a3f84b2a857c81530a040ee827905f604f403c807500e2029c05489b101ea554c0e28353066d0dfeb09972486a7606424c931f1a7a024c97a40a985f6077413c828500f2009409e8319014e0cdc07a81c502da02a40669741190a194c879432985f6077409e89c285f7029c0ee814d025604b497e965a852f1cac0e0c78f0e8d03ee46283e2819f178c08d9026819b249c057cc1f06ca228a054d1dd142a2482053c0cd00f2029c0e080a7019a01e492680af016a025c14781ff0ef606ec1bc83750a5614b419b82030806211cba785b30be231fc14b40a7819a02a401280cf015e01e4053883081e75aac7c540cf819a077403c80fb135602a61408025019a02a420781410a5601e40ee80cf016a0eb413c8d3101f61e8417d833101e50bee19b90131baa0bfc2dd872f233623ca067c0cd0152100c0a0852b00f2077406780af290a211c2d885b50be213c40dc8a3304f20ca417d849b0d2e538a17dc0cd049a02bc42385f10b665214201840f18fe0bea194c02503ba0cc4177820d0212437217dc0cd00f20504296833705f60bfcac887ab1bee4ccc89490db0c32089401f83a71a9e382a17dc0252bfa3f8c3a6429785de12d4b10857d0ab6275a067c0cd00f202a40ee80fb1a6209e4207852b0a5a404c6ea85b10b7616f442397ef002a4a64b10857d0ab6455a054c281019a0d4c20482852f4e24cc29580a9052e01e40ee80cf2fde03ec519923d09360ca44c140cf850a03341a989330a5602a414b814100f2077406784f1037228cc13c82fb0b1617a44c142fb819a01e412681dd0a560a141a98933037228cc05784090a5a02a414b8025028257f40b786f30ab6042417d82bb1762564217dd04917cd033e14280cd06a65e9c0128031028214ac03c81dd01f6033c02582530f42466c817872e81530a14018807903ba02d4054926108fa0becbd3893d08950bee03c81dd016a03ec06792610152106c49e97fc852f154c01282850062050418c80cd0a5a01e41f3851103ba03842be88e305021ca414b80af05f606e42a2854102d605bc13c824d009a0d4c49997a7081223b42e78e652466174494a82ff066256446fb8bcd0fca48da1a9c279019a01e454d841a85f74c6414bc0cd0a5a15f4394814103ba238c14280310a5601e413c8d3101f60a5cbd397ef0aa212d494d93d8852f033403c81dd01f6033c92f8d310a5a15f43948281050a00c429583e72bbe34442dd873f2fde154425a929b24760a1407081551d063d54709914b2226383c74640d3a5a6299a066c0cd1282034c07b80d3019a02bc05380251061034e14b852906fe0d4c09f807500e2077407a8025038a1f644b582fb1a5a034c4ce864d25e10bee1bf83532f6a0bea14bc281019a0d4c09f829685f70bec6f082850c6a28d44f188e4946b18d47848a731f063fdc270910a92830a3c6b68d3e927b15bc99e48f98ede1d1a1bfd39d06fd239678e91130996457a1bfc37f027e0a0405a80cd052f1444142852f11f24cbc14b46538bc63fb492c906a852f18d497f8b15052e3a3478e817d21c90dfe05a8353819a59da14bd6e11fda189c31283211839066e71c825281e72934809409181220dfc3298352819b23940a08149127a03cc781819b0a52033414b974f0d2e1d9c99c4297850a18d414b493f83c64cfa14bcd39202503360cd8141127a239478180cd2ee6025c101828104f205240ee829706620a1431a878f1392404a14bc2850c6a0cdc3c782fb176a1ce4ae5837f060e404a0cdc93d004a05044728f03019a5dcc04b8203015e03cc13c82850c6a05240ee852f052e5dbc0cd83311b6208340b7857d1615066e01280f3050209e419b819b0212532c09c86f2852f0a1431a80cd11ca5dcc018893d1f2a0504781824d014e0a0413c8149063214446a6893f05ca355c82591731f623c7483c863f0b560a5c041915f23aa452a49fc2850c6a355c7d88e131e3a085c16e901b2076554ca80493d85020a1406688e52ee6)) (q (ReplayFast.packedGroup 6 0x1843a682c3016202dc0c5818d015618d491189330042105429584b1024209dc8958e9682430a2474b806584d629a2030c2c30c6a01840ea80771cc101860dd85b30bce06bc76682c30c6a094c2d88021009602cc0b28025035a21a471c82650242019420480608f1701c400c46af97922ecc5168bc729b62f120ddc197036606bc766894700420b0c01286a70c5e4b340dd86030096019443480b28377364431a862f1266105430089ee836706ec0d946a78e7e1ce44ac862e8d1f1cfc39c86c722f90086161863528b617ac18b80212d720062010c5eb062e00841294317817602dc423402185865254a2d824d00410b0e012878d0cee0b0c47f88430e964b1418b94912912516c0104317804a0b0c47f8843258a18ac31483170b864ecc357868f05ce5a3c66086a7061a24ba347c6af058623fc01288430c5218ac18b868f0b861e344b6899f11b61df2357c78b04f61aba4cfc025058623fc42186290c560c5c962833127650c5e14186770f1a00942e795b313ae0c5c52583368f171e3433b8025058623fc421874b258a1e2ca48979b21d51e2e99a878d050619dc91782c311fe009442192c50e96154c13d878b0d2625b46cb89550d8e249446dca49157d1e2e82b86930db218a41428613004a019c20a840d253e60a405f81b90362070c766842311b65c3c6cb89550d8e025c375899f11a629d46688319093e26bc3c592b91c661e0c38788cd10aa28a41008b792b522e02514cbfd2b5230223c5c78b039e1bec3de87c310fa20d490a83890ea21e1429a8cac8f1736348f9878b2eee48524d7c22d0fea1fcc3e288cb135e03ac5698acf0a421c4a4d7c7f3119620d43fa87c5242a1bec578893d8f0a1c3a37dc1cf01cd0b0e33b878d004a02ec2bd972d2c960b0c9f0874b0bd2254c32f82530c0609eca5a849d0df523fea4388ff04f61e3449e85e90c661bec39c896d12b124f647f86770f1a48bcb8d8d05050a4cd413d80250e9a35fc55a80f50eda1dcc4d78ecd127a34bc00d93d8927b1dcc3b689ef2cea075449e49efab0a43f24d7c0b70156062c0c68637038a25ec00e805d096e59d42df48ff8d2619dc3c6922f11fe3b341298cf1239123fea43878d012e080c47f92c512b24d024cfc703096226ba47fc8ff290e025c101818d031602ac05b86930cee1e3491780250e7241c44cf81c5093a17f48c4499f850a257ca43869301ba44ac24a937b133e3a5a4f1d875099a445a24ccf0d093123fe34986770f1a48bc012874d0e96065c2f4865f11fe180c500849c91db094c678919b23911bee94780250f1a19dc3a588430e9a5dcc0ea80250f1a19dc3a58843266a48bc9f08bf520a21d342f4865f0c064b7c357968f0df605049638197032602dc3bdc1b902c223b237dd405073e5a646e891190f42335a357c6770f1a48bc1428025266a54dca2d86fb2b661dec3a68bf527c21d2c2f488dd1086193425b92ab2cea1abc28a95d88ef70a143c68677245e1bec01288070ef6516c178873912da2564b7189e3082a61a23bdd45b2a6e052419881d5027a4b1c2c6877b12db06ec101809701651dee4bb81d513fe387c1298cd114de092a37dd45b26ee0a0c33b878d050a275c19b831706f2075409792c70b1a07144b6876d0df62ec4962431793ae0a0c14287750ef61a5437980f50d260cdc09781d513de062c05b80ab223a0c5c00e91e9049a4a324f7c1d5025e1a54129900b2211275e3c6922f050600944eb87750ede1decb2586950de61a4c34895d313c6094c91d8e7312aa3fcc13989e493c70a140c6818b016e02ac6ea968f0b1a28a24ebd7830f1a48bc1418285266a07544eb85b50c5617a46bf8ab50eda278c9c4812f056e19340a549e3850a2c5cb3985b50c9a12dc70349d7af061e349178283004a4cd44eb865f13de292c4f149ef8f1a009499a8283245e5e0c4eb93b32521278e3c680252522173c6cb8633162e1b246a894a71a865a3c25e84152159275e14280250b7616f430087690c0a180c314968f2506193458b84b72cea428a4e1c3b1076616c48d649bb8bd6161a4d6ced508a23b4a4ced46d27be33ba385c6850d0e2e5a384d7ed0e161c247e7435186a2334a4c1c5b50b625312358c6b109ae3492358cf8d09823aaa334c78d0bd21cdc33486b113de45f24a0d745076124fe0ad9330927b14fc70f4927874a148c2004921a412239a376c42526851a9635286ec91f3188cb7c48f39c2e13846d348e5a64208b2471d265106e1f14435954701d9228e18c82151376117c804487b8c7e08f2418c03d17f64f1a11bcd6b046e33723f2ce5520511f6688a910308aa44423d0c45b30891bce3b38d788d9b469c07546978efa0c0c4be4515990a147c28a42cf859e54ba329c57b032d084ea548b1f0425193600a801d00f5181e33b80308b1b014c06f41138372044a2c5c307041915460e4809f030914063ae955688a73a5488f845322a513f68b08451228913c678e917505c63ec223bc47708ea1d3224ccef11ef110de3039240874f385c8ba83f322810dfe8bc92e686a71bc475e4329994a364c5cf431b89fa28ca187d2a1147d0bee281860b0d9a1c0a0eec0f521e902a626d8f1a80eb24cc5d84071815203dc054807500e201e40ee887a815301e405880a885db148c3d5419b8f5614845eb40f58ece23e2054d6b900f1) (q (ReplayFast.packedGroup 6 0x15741749539189e23342948cd1105a4c32094c28d14de0d8461c8071158e072451380b506622ffc61b8f5509c62dfc18c8a73283246d479796fb077633c462781290686314a271c78100e22b1cb7991c3187e4ee462940b5816a0bc451340e9851a29bc1b08c3914e62ad4074936f187e148c0f0878d11d631443b9874d0aa606ec51390c5262214a462782e917fe3b3c30292a281d329cc1468a6f06c201c456381c91872009461a827b10322dfc5288c3e816b29cc1468a6f06c201c45638c39144e1b6405a85af01d230d4450872d04f61bac3ae888d16fe4ebc76740e986c201c456381c926de5c2c1a18c3f1886313c62886ef094215744708881110621dc43887c32cb213d427384e3034e05f41f680e88b5f02d436c8a73051a29bc1b08c39186e16bc3c7970b0686313c628855d11c2220446393130b9630fa2d7cc370db20a34537836100e22b1c61c8f55146d02d636c8a73051a29bc1b08c3913f227f41b78bff0de202d461b87810b5e1e3c39f8c352fea15fc968920b0ac6223430a861b0d4a45ba2d7c611016b0a34537836118722ffc3788a270dca1b9c5398025183222840f0936f068630fc62885230c4e15741748c4f0a5204c405a90bf2e3616ba450ca270db20a3461c8c352416184c8624611851a29bc1b08c3917fe1bc451386e70db229cc61b8611187e3d54905931318a518463c086f100e22b1c1b780250c4229c42918c530e1a0d0c46688cb118e314443c8855116e1604391855d26f2048c9bf967b1142127c627842316fe19fc29485fd06f61842539c025144e0a3453783610cee30dc5398c390f022a6c0388ac70cde19ec32c82a9250643a40ff8ce495370a3453783610cee01c400c8c37187e30e432c8bff0de230642918ebe94df30e46108071157a2a6c61b878914de30a400c8b0717fe1bc419188e71066231c585870f0db24ee43a6970118692c2e54d8efa960f2a6c7aa8c21065a29bc6148c2100e22af454d8c37051a072c6c788e718625bdc28893b92d9a30d4a9d8c3294df30840388abd153630dc14681cb0c4229bc1968ad78d020bd254dc28d1842072c5138c3915362ffc1988ad70c262c1c6148b0b186a5c2c61985230dde2ba63c2832d15d12c2e5838c2918723084292832d024d2c1e56b86130cee30e41468c2103964dbc5078c350db20cb4290964e95af43145134a9b98420a340e5878506460e2441b9219153630a49b7872d18692a6e6108323051a072c3c283891066231c31380298a4600a253ac67721a929ce01888ed80e200649b8428d851a0d160388a84851b2cb40e78a27004a0d1433b880704f6431457c80c518721e141968389106620dc46387c514e61c9c394881916720a340368b4701ce025c4764a738c264b1436c870f0dd61bc465e8954868b2cb41a28a69865a2d421a2cb2d186e1e244738835116e30e41a28f55169a1ab453493b90a462ce2537c6a3144e0aec7aa832d11ce20cc41a87f1116e01b41da87b126b208ba534c75d0f121a8c7aa832d0e2a2e8c4734345987201c435181d31eaa0cb41a2953b1512462c5a38b491672154c00c93e12759289e5138a6916420d7c5834a6986c20d945db4a51818a291e3c1852500da4e6251fc097251528de61a97f52df128d631e9358925f177c01d82d1125e1f9c8f343418682141a519cadf15ae146c56d4a31aeba1452514c5f1297d27c696f968e93df0cc495245ef8bde51724ebc071081a40aa4d7c40f02a1267e02b94c688d311a41d8407b80e201ea4b6c679006124be4548cee91ff024c4f348b1a4ce522a408c5e90d1d1ec69a588e68ef7020469393df278d17f63939390816302c488e41af804a17f40d746e380425e0a1f2c90726a104860909019003202c496796c52d71048609083e50be20c5a1f2c1210be2194c42380110026011c0d981970e7e094c371873900421ba449283e48e6b1d84afd46e38d961b1ca0b82692bf504864ec80f50376048412986e30f22076413b8091031d1b8e090922303761b8c12981af01ea3b343a694f123921dec01097832e5a1ec4bda80710512099439a47b1835e5cb401093351282143438387b10b6a204449c81d5066234223d8c9410a1a28da3bdd72d0f611b8e07a81211d9a1d34b96825329e247240d792230ef61b8c3d8c7210806101cbc2477bac4e0bbc3d546e380425cb43d88121036606bc766877b2f6a1b8a3d8cfd10bab17542ef91728ef75cb401087ab05de1dec2da89408ef70bc419881d512ee44e2371d2d70ef61b8c6d384cd1c2d1b8e01a91e70fd222c437192dc8ef73ed42668eae8243009405b80ab0c6e5cb491183170b6648949cf874d016203d403081212f6a1cd40ff91e5051e09ac4ff47358042404a090c74d2e5a00849cf9223062e009405b80ab0c6e16c48f0818d03761cd44f087b100e612c401694bd19c65b54010907721b64ba426c90b880c312548e4840708064dea010c06104a21dec161802100c202c40908cb30bd20094bd386352b724b3434788ff126d24464f8923c91ff02dc01288ff032601cc43448ff816223fa3bdc2c300c202c405b8121196617a405580252f4e18d4adc862f259a1a3c20a92ab0ef6064c47fc1b103b2236e12690ca8243486c0dd82c300c202dc01280ab0c6e18d4911893300420484bc2840d13dd06ee3b289108243) (ReplayFast.packedGroup 6 0x9477347a389aa135c790400186760b142ef863f06d2209441491bd0fd208f400091e68f430b7401f87a28f330f9c48f444f8f424534227916e8beb177422885f511811dce0d98d968ed7136c790470980e200641d0461b8366186a358c62715d1120638498051ee10a3e34f828884074f9420d41b389021ac414782031abe06ca240cd0d0366011c5c0428f9a1a0a3c240821719851a661cb808128491206a2d81b286f7104ca46437980e2236a101c2030366330c03884130d62006465c437788ce1e621bac6f121e108de1b18aba84072de468641b38366080c3038d3e84070dd418c84808367351c6a8820306f60ddc04b8253296a08dc23e81b286eb34345948d510ee60ddc3b5837906f60dd45bc86990bd233fc19b82bb00e20a2435b82531b0652d46e7847d07ce06cc4e391e319752e065bc8cc28d331a646a84b79842e0a3a594c09704052c9ea53912a83670dd40d980b492971ce439f894a862318141884b2189f2213206ac13501a92c7e3c8838b04ca2722413ceab1d82052410b8da28f93209c3e440a588b20292515c4f914552c2e28d91cc961317745e94b078a7a33c2571c0f52f0528ae7fe80232e91029631e808124da4f7c0524391872206040bf8e6c87230e4487b44c783b2063a092ca2b024a137c263917a95ab072c689454782c2151c9e99190957b05240a191d295372ca45934a75a63a369a538d1bd101a29c2539c33b10bd29c63608cfa815302a4780447b80b2101c03d4305860a2932019c47b1d5e00cc6db4a6fa49e205490949178f02245a52dc2ff133525be0808f5c8f333cfc4238013002a40e239ac5df23cd182e2ef92ea88ab023c483844681071cd401ad14b08a2444c22a8fb122961134a48917512de459c69a97b523c20f9c2018f1d1c2644f4027803503d60e5c11090b11a3e1f8c8de879b049a412c041887b0f320ce407e81010c1641e427582b9240a0bfc80d496f88aa52444b74455a29611548b649978ae6589a37cc11105fe1b5437c40798262259403c4819a37a0ce411e431b831a0c6c4ff473590323a321e7c775079d0cf6012833c83eb07d439a493f8bba265a1aec55d127d070e1bb835c803f007c0e147458f1e1d120fdc67d03f5295609594bc80b7016cbe8416982d2393a527c1ad260521260868848947b00940ff828f0f1a37ea4b4c1d300e23f724b1c1b9147925463ee92308f2748548804777804a2952335c5dd0cc1169e22f9250891300944a843cf8eee293a03cc0790911070e00883ce81af1a4c3c9849509365c840d881c301ae169c4b1900709f6331a21ac693256a14acbb383cb275a49f452d843512d22984335862b1915294e2ba8ae28e8b1ca43a241ab812e06aa51bc677068525d6a47870e92db11247c2844290631adc82743d39f620f4c7cc41fb8f1629d44ba937112da30fc33b8251049e28dc63d8635065a40d48c28f731cc6427c03f836503f620c251bc6771f0525d64b68c3f0cee31e43c489751672072c1c38835116e19647c186a892eb25b461f9335024231dc0388ad5260a4324267965e92db0a0c1408ad50cb231e486a896d12ea611c59c4975a4f6158c63b496da4f631dc3c381d124e2224c45b945304ee2e1a34dc0ef2552246a305c0fd02064a648af447b806a00fc6d343d9a01a3e4a1eac3d51f62175c7c543d58bb2179488943b7a8b261ca0edc3b70d3647240df81b1092a0f541e681db0a5e053a0edc69b239206c40dc84950c06076c1e6906f090a257cb9f80450c0e48ec7ca847d2f063e0c8b9914b0ffa3a321dbc69b092a0f641e685b1076e182c23d94c708f911ee30585b1079a0edc23d85b10d3647240df83cd076e182c4b681b112ea166c0a749758d36182c2d891c903620f340ed83b712da19e48da97748c171a6c8e481b1092a182c8378a370f1e25d42d24a378b620f3434d81db092a0f641db83d50c0641bc8da85bd146e29bc538923b05121e5c3268f8314a61ba47844a718d3612541ec83cd298d29be34d84950c060f641ea8a3703b646d4aa58288946f1e4c8444a2b824a3caa513d2112f4d2286023807a903311648a5480783fe0a3ca50805b00be27fa109c94b04251a6667a84e11b1117f634c85fc8d9f0d8458a46b186f60dd4352c0710511186e2f68669226918460128f3a8b97075401280b327fe35cc94345af83aa00940c98197250e021c0b080451611162e35896ae89c705941bb895f008a402a030c46700c111062498416887747d4040946e884b338467443518d9e0d421b7c16f096d0cf64db928c85f308442de9138851b10ec220404d999628aa004c009009a08ec12a923e82531db43b2894b0b1503a621293430197491479940b5944e0a34537836f06c230e453980b506320cc45ff86f101d231342c280cb186e3d543c086851e66471445a8723118e314453383432fe9032e1468a6f06c201c456380e9189a289c05a833117fe0c640e48c3904f61bc40388ac716fe3c1499288051012205c3e282f9067a032c3c18c5326de30fc036927881d30a3453783611872289c05a833117fe1bc401281290f1a201c862827b01d23c14450828f26de4d54b8d88108253289c1468a6f06c202d41988bff063229cc0388ac7039230e461b8f550f02138c5bf837b01ba1a7c0948c3f067e01b4629878f03c20d0c70f8c510a46)))) (q (q (ReplayFast.packedGroup 6 0x421c36487dd00c112b601d856b095a171caad8d71098214b46bb44ad8b0a16045aa817d1a91005e01d85f119ee203c5159773002a005c6bb84c11ae21b241bb969b109a359485b9789007616142bf8c930e8611646c243e5807633dc0cb83e5101e28ac00a80471aee13046b8978710990f9601d85f10b0a16042c1857f2e76119c2b88577075a29946518ca72e860f9425690b69a5b343c1128d80999b2174b9944db89f61cfc61444c58b0a160cb97403b9b16136c6c5803b19be131423a83b90bd6343c6c08cf709b23332692c44d08a23594688c0f71b6513162628d7a999b35dcbda8225198913162628d8a8077362c01d8d7b098b137c67b403b9b1600ec6c28d0f098a136e6a984e119ed13162628d7106ee35942c2842d10c21fb468f8cf6898b13246a984db1aca13146bd8ccd097e35da666c4671455136e2c284da94575224bda8d810ffb3314322c2251a1d136e2ed87fc879316142c183c888db33348fc83c08077094466f8d491b1601c4128803b00324dc423684d51aa511b66c5846d00324dc468788970fc6093c6a991c10f3613246958d771ae219146b2864929ca5484515808f13ce35841e18cc488db00646c593711af6136c6a9403b889a093c66f8d2b1a1e352401d88970fc61fac8e087b9085652ec6b2846d1af534361f583c09a1300f4666c5dd19990f0e2c28583009e0fb41e14cff88a25cca47fc08f11fd2ed6b8d8d05004a17a45d895eb0d1d02c60c6818b129e02c2412ccff104a2ed47f582151a0f10948044bb5976a0c640388cff104a075405b8d0113ae10541ef895f131a3e442278d58904b2ed418c8d0729be18d420a80771049341e0ea83191ce6306417888d30bd210544e94cfb9a0261a25dac31919f6537c6838e7319162ed2683c31919fe32fc1cd8d01816e20924f0c07713c133ee038828903b20c6491a8765244233ea67fd48111dd33ee18c88ef28aa27925d5cef321de2eaa67ad4af096133a6041917299cb099465e4cdb80b6404a621d3452f09307e008801b1af92cbe78e91731f622c962ef8a47807e5322513c1cf2c0925d605981630b95207626b84bd1e4d0f7e022818b12bd063e94381d50c22063a0c8c19107bd0e6e1cd83d887bb00641ee4237950208dc551481b808a0542391c13123dd1ac61549239103a0a92346c623122e1d74533467583a2291a332c1cf0d610dce3be8729183d057e2f58cdb080a1b64a2d861326b6113433a86650aa615ec2b784670e721cfc012895914da60a451382bb0dca206c2e786bf0efa1bac1188639050a0c64141827b048e04a40af837316c2462c59b437386522d7c5ab8afb16662c942c083730d1a1e143918974865325a4916415f8652482c56b8b8318ca308c62c8d9302be1c8c4028809118e2154389853925c2127c6684ad78f0a5ddc56a432986122b5c1948c3b18da493c1b091da95af462c5698c5d170a4e5c7478de926b244ca33ac675188519962f58cdb080a0eb4a2d935b0cc9289e35a8ce48ccb4f84012847f0de6339412980950ea6194c6ca86e50576184c18c844d144e173c3028cf50c6e05340e38ce906da2cbc6e886651d5e134c7d746658bbe479c3f388a90cc62b5c3324cf584ee58ccbe493da99d31814b4c4ce580ea33863c6877299bb009430d4cdb8cfa17ac31a80250d6a334eb8d86330d1e11fc30089531dfd330e66181251c4a3c821a3c159068d332e1f38634998704947958f21098a3c8a0edcd3d293616ec0ed94e5091e279a660c41119b50f661ec8ce8884b394c22f901c87b310941ec4cbf829232f67f988ef91de0854111901a91df4b2c7a0439b873632f4477845f1f9a08747a448ef9c96087471e439b91de117c1cd4cbd842a088c72b845f205921d66e78f408367392c43a8f8080f306cc03c4831836620c2182c1b306090c6e0d9831a93d706cc4f54cbb836644e217cc1b305f1289e0d98a2693db06cc4f640b1836602c247fc1b311fd1a3e0d9868e902306cc4084669836619a2353c1b30d4d0d060d9834080cb06cc032469783661a5a07dc1b301f50d460d98350997306cc8c94a1f8366287a659c1b31ba932160d98ec298ff06cc77c4c7783664302638c1b3209d310e0d99180987306cc9514a6d836629b261bc1b324a927fe0d989fe966306cc5984c35836644fa619c1b3223530c60d9913a985306cc803410983660422328c1b30ca1307e0d99050981306cc70f4bff836635524f3c1b313cd0f860d983e0948706cc5214a4d83662932502c1b3140906460d98190918b06cc46249238366248a4bec1b312f925ee0d9897a92f306cc4bc4973836625ca4b8c1b312e125ae0d9896a92cf06cc4b3462d836618b24b2c1b312c91b1e0d986c692c306cc4b0495f8366257a5fec1b3236d256e0d9895a92b306cc4ac4955836625520c4c1b30311042e0d9810a929f06cc4a748dd83662372345c1b30d151df60d9877c838b06cc0e24bfb84da5b025fac1b30f1a1ca44ac4bf180b2531a3b5c4dd0ed52f4e3708f20930306cc4c0824a976f417497248e3839e1a1406388e311cd2ed67678c18976709440cb4b97836627b4b2240318032519c0184501955618842804b818392072c563c071158d2de637286e70b9d1d660d981d50eb12ca609791ee95d307848e549c78db2336223dc04708f5247e219849c904b) (q (ReplayFast.packedGroup 6 0xf2c97b451996a2077c0388a8500e601dc033852b004a154ca738b4d03a20a0c5a78f6b30ba2d1c1e596cd231e2c648e18af901ba1d3c8a48bfd02de33c226dc78500e22a140e78389106e48642628b4d0a4250b2262c5292eba0cb426d93a500ce2d3c0388a85098a14645a344db969e01c4542831909b614662e38b390a46248226dc071150a2d3c18c88e7106a22dc7998b46898b031c3db8b50895b2d349b78b3888e706b4c3044719a4632642898c9e88db11b47018e0109ae3862236cda31b5612f46d4446984d60422230c96508b70064129445783be04bca68444f821612e2222d5dd123510b63669598876f1e0c1db442b9d6613847e2442999ae49a428c852519310f963be888b18510f464d68ede8793116c7d743c3a6aa14ba1e0c44f0fb10bae434897a8567547c20a8149050a17a49a08d050c9a1a44300876913a6254c46b428d82e6257a121d62711f9059635b815102ca202c12193e10eda17a4012868f176a4dbc03b8073005a0084124828d0cad090e0a886b710161e3414280251d9e1df4421864d260e0b9a0b2c285141e193417581bb156a3b3c98341618772094a025c9e70095045627f8c3481bf1b2c08a86e702ca0acc15b8161003a008c2f485b103aa269c0c9805b0e7e1ce49b18cbd0d2e09bc144869301bd05960b293e9049a02ca08ac6cb022a1ba401090c483eb0c343068211003a25c208ac6cb03ee045439f87392a361ba401081a9308e075496381f5031602dc4a7802d054e256c65e41f583aa4b1c0fb8ecd2016094c65d81f50512090c5254115822a065a1d6d2972ae20b74b4141158d961ba436582e502290c563a18bb285ef095407887608353009448441a18e6e1cf43348c70822b07549f092ab140250049568965197601143bc80570629005e00b87da81b7005c44f40d79f92137475c403b8dca1b9c3ee403986a2564201bc5e90d8e173a00bc0d71aee005c01c8409250200ea00bcd2d198a035c6bb80371ac2102c02c94c7002d035e67b84d71aa633dc00b803b2922134c6bd40399ac200de67b80371aee135c08a8d52806f045406d80170076354c6b880370b6617b42f48d851b02343c1f58d0d10961e6c42e883d19fe549c6b2845b1a3235ea01bc03b01b635c436481151aa606a40d08037198a00e41f58d812a3e052406b8bb11a8226249498c18807300dc66280390f3620f400b81a9022a354c17b80d704b3267c65f40d78076005c66e8d850042349201bc1a1035200ec06d8d71022a354c1dd80170b0215fc01b83ed07861e6c41e86451b0233746c285dd13720ea46b2845b011635ec39c873f0a7a18b464380d70889068608a8d5304b2331401b83ed0786212c3cd885d107a068212cc0390f3620f4425885d035200ec08a8d53002e009412c83eb1b02186c67b8d8509ba33fc6bd846f1ac900e608a8d5300760f24686803884b3113408a82f71aa506a606d8d71022a354c0d484151b023434425879b10ba20f403883e705ee0eb46bd80191b0a33fc12c8d64875b01c422d80191b090bdea938d0e84b300ec3648017198e346427d873f0ca106a61f3803b01b635c436481151aa60eec00b8cc5083600dc1e1884b0f36217441e81a1035236142ee89b90752359422d808b1af614f426d8cc6835300ec39e87371061068600b85850b0211341d485a90bba10a46c284711ac9045608a803b0be252fc00b4115802e012401d85f107ce06842098d81022a0f020d0c017009200ec2f88cc5098a0456a42880f231a212c6c2844d199a359206dc1a11aee005c06d80490076517c9d48115198a0f9c42d879f0989036e06d8d528343130467b41158076005ca488d7b0be21614a42918d1b0a4d946b240db899633da01ccd212a3e360200bccf7002e045400b803909ae35da01cc0db1b0a06846c081a91ac200ec01c8d7119be005c22f85dd0d920e8c2c1857f164213e40878cc704b2359423e82f7192e0f9c2cd859d17fd06a666f8017007a0fac23641a1807600e46b88cdf002e036c6c2845f0bba1b2401e85e90e721cfc4ac80251a92173c0be899d0ef634ac32a8d6481b7005c06d811589ba35ea06dc743007500e626580178076005c1f38d5300723604a3187fc807300ec6a985f1002e0f9c66f8039076200ec06d844d08ce33dc6bd8d8502fe18d435185810afe15a444488ab0cc5036e2f884688073005c1f38025007200ec30d8d848073005c66f8d651a1e116401c406192b218ca01cc585085a470445388610f761d7c0d081a90eae177c4ee93eb23e9005e66f803b1aa633dc1f280171af605fc01c977319be35ec0bf80390b0a16042c1806101b62d545a985272f11036e66f8d7b02fe00ec2c085830b8e2d245ac84612f123614a2f8dc5003101860bf803b0be216142c1857f169a2d5c4ab8b5b08ae11846b28d850c9229849d64039807617c42c285810b0615fc01c83ad26b62d5c4ab8b5f16b610cc1e8935c807316142c0857f16762d04a768b3e802f33dc01c803b0b0a005c226846708e635946c28397010210ac43087bb0fda0184a318d0f198a07ac98494970f6a0454034800e80c311342338d65085621843f684731b0a33dc2c2857f095a01845ab811b2612343a030c467007617c403083cb092a5d6401286c90fb9018623380db079a0eb401d85f10b02160c2bf8ca714ba) (ReplayFast.packedGroup 6 0x203c869403581ee59148f1801907ce021404389e7172e36cc01a823b0b56373c3ed84d71e3d1f6ebf591548dab42b426b8ee48b5703dcb22807d010a021c8f18019006a340c6d98b9713ce08ec85091270112410c74e87db1e1600fc02290d10b56418c36a87dd0ffa0ae4111913113ae502442647fd9a765a6a3eec15505e2479c15b88190fc51f6ea9e8f0a847703dc00c87d91dca0b74848403581ee2e5cb2280351dca00fc2ef91e300320f9c0448db31dc61f6c16e8dcf0476479a3edc0f7172e422c01ac0f72c8a478c0448db3006a1f642ef83e71b9e08ec8f3803f1e0108ee81e9356806b03dcb2291e30032021404389e7011201f45cb8db3006a08ec2288f1309ae451a01ac0f71b66088c01a423ba07a177cb0d92491e0240fc168803f0b56479c83087e3237a21ec11d84c106720954886948326ee26223ecc2d705a23bca3dbc2f10f551ed63d58c4b06ca2d123c2c25308b64bba3bdcc7f0ec333c4129475f8c52371a123c24706ad1d5e35a80368e8338c46798f8a8e431bac645861315ad024ea20809303891c1e1b6813a8daf20dc42a95a88d2b1a5434995968307060c09d431f863e2242368c15928191ace1778f3885f30bfc17c42aba8b60aac366469b88ea31da155c6b328b64314a2d96c30d3601c43598047066a006414482ab05de203c77982bb13de099422d894b08d6438c86b90e72d023dea155c6b30d360cc4a2d802505f25b0a046c073028604f40388025136e0aac48689eb005a023422d42f980e6050c105826b13d6195417c46b38da21acc2f8951b0f7e1acc2f8869b080e104409e898512724382359c69b08221aca368c69b08224c42366d0e51ef6088c845469b80e21a6c02391b10b6a0eccb659463028601ec4af80530d9a0bbc1988cbb0e9a11d44ed46cd8d360524a3186b3a8b63fba34dcf7b28b6422c11190e485670acc31a42fb8eea0bec24e4691a6825a6c5fa86348d1f103ca4393410c0618049ad96748cb309dc125845a8cab01cc03b89b68a9f01c456c80190ca2153c3a185530caa42b4988870721f2323a32ac251049e2b6400c854f03f6194433e866f0caa1444a3390b127da53949468d570cde19f4a72867b004a1d0439d87431eb207842948d4518fe48ac5ff812f12d6126c36b82f11bf1195639d87432589194635b86458e821cec63845b992d20c24599454f8e821cec1f3854f0bce01822a7c3e70a9e0f9ca3390a50e761d04462968b293a1d0c703454fa8ce5ac4856454ba0b6099479742d585aa0b4c79044f98bd641fa1dcd1bb085d0dfe854929c8637043cad34301aa560bba147c0492f6a203c147939f060214ac67a430186fe0a3c9cf81210a5a15f201cc2bb00723a1200bc017110d0a3e1478301077216c4a3e8cda86030a3c27c8049101e47840c6824d1a7627fc1808c3306360ee42dc8a55025a3dfa180c2f105de042418082b889f30a3c1dc85b923c201249cf8071294208cc681816f2c4214ac94c428f80e200949cf8049014a0a3c4a694a11a06152c2a7876d0da2576c94c428f814a022c119898d1402064c0ec918d0b66111c488929f051d0fce1f98f1c814b100c9b884f9014a45842018cd489f3100c27c89c2814b100c1d885b1076600441f184f919aa5e048b1840319aa0ec42d883b300220f8c27c90df080633541d885b1076600441f184f91e2e5e04201939f19aa0ec42d883b300220f8c27c8fab0c8a16cca4487210cb23a1c8af80a5228a5cf424684df22ba53944b9978305e2409a324c03f05ba528a322c2e305be3bd2316c2bb2d4d167e3c787430b3d186ea0c8cf88b535d8c24a4585986208422c0c1d10d3515ae2b582150aff3e2c2bbcfb509c23aba2b5d0090ad33b14270901e8a4f11f491d813a8a3314ac38144ef83b2500206dc6eb01b5136e10088d90eba0bf2262c60f00c62812256c27904650d1610a8fac8647048c5e341e78d66202a068d3e1062a03420a9c7390e7e1df209dc32303ce2cb409d8b4d02a6049a0f3c28303cd04ee0f38b51064604ec5a486ef050a2a149b78b390cca1612191c1e702762d245a8851d0a3612b20f3c13b16922d4428b8b511ed62d3c0a9813b16921bbc53388cd119e486441c81e7165a0c8c5428583169a500c2bb4323969e054c5a8813b16921bbc7b58a67119e20e40f382811659079e0a988e70689054e0a98b4f14d22cb409d8b4916a201c45428f6b0b022d3428d97bd0a4d054e53485848277136c2bf851916a215a428c8b3916a204ec5a681d10a0215ac5a7413b83ce0c8c58c8701027614645a883332a8615dc294815304fa359a191c51916722d440388a8506460cfc2778b4c864714645a886f116722d3c2bb8621165a1314191953f169916161418b2c8a33136c098852b0a32077c0a645838a365bf22c0c79716a21a8c98985768aff0a0454245778ad22ce45a7807104ee2a1457c80c52cf6098445a81ff118e0c745a4981510062c622b4cb39063249ec5a68071150a15ac2b48b4e8ad7074413e8a5115f115a63c18071150a1494a168893116e1884914852784ee2be226dcb51165a0cb426d4519850614ac098851908ae408a28ccb4f16a2019cc0a8b190a320c9457c8a6f04021fbcbd8451983be149c5a78071150a019cb9c851911ea2d32293c071150a01cc03b8025017e031c5fe8b4702de))) (q (ReplayFast.packedGroup 6 0x97e9278a3f04bd1316008801b040e216225ac6850f0e504222ccb3d096a56044d88dfd07ce01c459e8489214a0654608864d04b2088c8898e8d10621374265916d22be1b2477e8459229512d624490a505ae560212cc9b11bfa0f9c12c4489936205246fe4461933e32f2229d12d1bc248ea216c5e90d4d0abe2e182af04950f969578b610a262d720b6c16d28a9024e049847c87a30714085836e861f27942c3968e85fb180c97742eb8d721e440388605051209943c242d58a5612d2164c06708590ac6c2d8fca84ff14a4988422d8db206ec9d6419d844e087c17e41939f66373c88a41639c523d2a074c0190e99039e1208460813b00941754031a66a00c405d8c5318da025c0388acf013a311c313806d01d61f044288926819303146058e23040208b43fa87ef0f8a493c40a80e7033a136a053c3310ef1027601881d500e2009405b80a700e621a40c98553013a02ac31b8759005a1a5413d897b00ce4cd412682510176025c56780eb2f061ef443e87c10fe2019c13d8b830c261ae43158629081a4ddc2448495104a308c21183e5045a4dfc1008c65061e302a053c031013a009405580b70c6e02ecbc2828f00423cd4809409da66a01c45678031017602dc0558c5318da31ac31182510512093404e8c47004a18dc0ea80a704d613140e2941902ce31640748c64814f01c499a8acf18d631b431196010062025c8a48c591e6622d445d88c70f8a03ac0338a492d1a38ac62f409d87ce01b431a8ce91c261bdc326899f132100c699a80311792065c090809d05de265c2df802105e20524841409da66a065c2bd812118a600c45e48071159e1d0c3c98c6d013a311c5da83a500da20643138e051d320524173409d9d9a4cd40188bc90166058c0b381970aa6075480585cb0a2214ac84a8331124a291496d807700e6183450240318166059c0ea93ff032e01c499a8acf02ea0aec43d857b18a6048404e80a70e865a6c3c993b329ca00c41e880c91eba132c22940a7816607548059335032e15ec62981210d4201c401082bb27fe0b5416480a70b7e381c1ee81490a8e0ac417f827e8a8f3b6406440a78576151c50a80a70c0e3d5a350c1970af60aec77988870d420b8c2708f788d431a842a392c0910f15ec3a193b329ca2d2a43dc0b303aa4cd403881210576058c0b393ff032e15ec629887b142a5a6cac8487b832e15ec15d892d0e861e4c43d93b3089121ee7178a2f058e397406484511cb5218643c87c509ea069c0ce80ec835702fc0d58ecc90bb12dc8ee485b851e106a3e4d71b25be2c72268c077031d0c5e28d942325a62c2a058c025183d00c65178b4b02020b1c08e87c906d5000613b885b0002075496384d10b96611c0c7813d0b5e02c419980b7004a01cc01680fd0316071419a803105060c5c42e812102ea16fc90395911e02291c7c5485d86660cd40388025292201d43c887930e72105c08983cb0926321218bc5d1062e055403a8f9490b700040ea92c709a2172c05b8025031e01cc0169847027a16bc0c5833500620e8c42d85d102aa379c374485b83aa00c4000984709a2063c96385cb016e0094039802d01fa0ccca2a885b004241da42dc07109ae216c4de80df041d216e0ba8a471f591f6ea5282dd1ff513be75c8ea51de63a9c756833b16111346c2380010666052401081211381131ea2a8cbc80032b6400081d5050618d41998335006204843c8885b04ee4f7426387db09de280426847db83aa01c41ef900b1d9a134650f87be898f4cd403881d5204e13443ed83df22d90006000819704ee15ec26347db80e2409cbff87da898f01c40ea82830002131c0b383351d9a0ccc8058a1f031e050431a80310f7e1dec8138ce90fb500060ea82830c6a0ccc19a803102ea21742778a01143e09343df902722e643948258fb1000241e242ec18b03aa0a0c31a833304ee29348094031850601c45d9803115b1216e3c8922e90970c6cb3a483583a6074456948199c7e3d9a405d62705dd1ac635882a48da30d8c36841f58eca07d21eec67707b91cce3c08c9a81ef03dc5cb4305836e0c12123c733048d0ace20a82b28f270c5406f47178be21c5a2fec66f0bf9007e00e801e8d2b0a1434a46cdaf86377a22cc4591469077601281dc8b9305ac2e4467986fa1e4a026c025009919ce2888a3082db04bc0b6466d87ce4c6a1c2c3851d1517be75782231e3906560a48ad90bde06540a482f1032a05243668e85101604fc40c86730cda19e43c5807123c619340129187162e1eac739915114ee189c02b899f25be48fc7f285bd2f56093c52f481984f61b360ca81491d0a1b343c5880b0292065417883bb029201c48c38b170f56361c2fd8aa30a5226845e446cd8f1618d40ca81491d0a202c3c5807100ce1444128828905e25064366881910622f645df8aa517a22f5c3c494ac90635604a828b3d044613848894819a66a461c73587ab167a05f4510480b8bde05247728aa9032b1e2c1598149032a32f2401c26b13cd1ff60f985bd0ffa08420cac67d0e6e015c39e8a43004a330430381948ffb170c3658a768fbb32ec17747db9d521eaa37fc2512b051ac637f86b08e0f15ec94745ab899a13d227cc9e509f25a3a1f9c2f72d5907960f2833684770fcc7874087832e1c1a042c0f72c8a2e5c042808723c6279c01a8413008a) (q (ReplayFast.packedGroup 6 0x341401783f101121e3447581bb085e35fcb8d86a3073e296430185cf0ba21d049448fa90ec2139433188af05061fb4a49820e885f0a141f385bf09720074326866c811300bca4483e702920fc4017971b1a0a1adc3c684bb11d606ec6bf808913e60a0c28384e5016a4cd442580b281130fc435b8d7f0f1a23ac25d802f07ce052435a86b7028e0224371857c8113180c99a8089085e5182283d4e5245625ca25dc3f10d6e1d321f8c02f07ce1ad4012971b1a0a1e3440885e9006e2fd4301896d07ce023ebb984e5010d00be35a86b7005e023a107d267196d00be3c683e70bd60184394876d2f36516c9ad844d0d465bbc00a802f12f259d40af83f10a0e19cc8b485df041e198c8fd91e6811f1adc1f3848308fa0a142b7808f176a12ec30183bd0ff21e1225dc6b7077a186c129408f87ce5c6c225980f0036023c8f18d2f12e60e7a236c4e114e901e60f0852900f111560ff81ca8887087c46c442f803a30da20fc56530d50fce145823125c90fb61e5843326b90fae3a8875b0d590fa614493732d5a5e0a1eec76f091a2c041f0430f86d21e2c18743c7961e155458641f183d607c47af43b98f46604a1b4c07107b909f61c58277060a05320fbcfa3044a452a0f9d69f22cd03ee02c80fa83c71ae43ab41cb847e4522070c85b083d02260f085292885010668a81cb139900362f29309148e1fac00687b908a9002e3e680410b5a002c26590730fda01043e685ad09ba135c265811d01fa002c270907b01121b2442680e109f6078c0f9842d0d222374012875e83e70a6c31841e38f9a010408e80fd09c216b4005907b0fda135c26e84cb01121b24b4d853f01c22c8442684fb06d2110c2b7857303c61b9c2958b0483c71cfc3be894b0e8607cc37485cf07e6078c327880704a5038614d8f60811342046f1907d0d922134b4d84fb1ec6089410b90851fd217a496687291479002e02087cd023a03f426584dd0a1202240fb800b04fa296c07086cb109a5a6c27d872901ae3cdc1b4c5e9147a4b3213ec00b0112142426e827d0bd2300213ec50909ba132c044800b2a360384415898706720da45f340e18746386c7dc82210b99002e0fb85090d9601043e6811d01fa002c426969b09f614fc13e80e1085a17a451e40e18f9a010408e80fd0a12022400580e104fa0bfc4f2427d8f9a010408e80fd0a12022400580e1109a20ac1e3956705ca400c8f4833906d10386b4d899b1e8e0fa4132894b0419002e044850900821f3408e80fd0016132c3f687b30772266c1f4829b0f5a01046dc8f6f1f360fb4113806f1f76038421692950f2609f458a43e9878e36ba1dcc3b9078e0a6c6dc8f43043e3eea1e3c5e92a365a3a1dcc30d05fe0f1c6dc8f6f044e0ee47dd43c7878e37b411183b91c390f1e112822121760ee6216873912a907de044850900821f3408e80fd0996135c1d181f708da3edc1108217215a296c81041f78112142402087cd023a03f400684d709ba1fb43dd83c70772417c0fb43c7ad3614c426b83b920be0a6c6dd8fa5237e0e8c2ee8451085e470441e8fa911910ee61d18e211446088410b90ad204a035e172898a8113142402087cd023a03f4005800d09ae1fb43dd88010746151c06b80890536288a044d05f011207de1d1829b1c9228249e34089a0be21340fb80450772015c4cf802d256a022491f825505363e944608f52877321341f5804520be5a6c29881f705363e947a28fc10bf20ee4a0280592e6a00b47a389ed2acd0ee627585030e863e741f48fc3078e11441dc43eb808a17a44eb9409280a12ec37e8ee081af1fb414d850905660e8c0ca8f9500821f3408e80fd0a8e2c8442684eb001613742938f9f1f8e035c2fb83eb078e1e6c41e83c92fe1149e3e68041023a03f42848547032a5a6c1d1905f0a820b540a2894f298e02cc293454789961fb414d8faa8a131fb4270829b1f69115622f93c68887110c6ed8de488870fb41fc906880cb18d420a931108aa110c284948100e2019400085468c1b03f4523406580e20a2431a8415088601c4a4085090a8e02ac0ba8045049a00940398d0103aa21a47bf89eb00ca03f4137860d2f4e485a306c0f32c3657bc92484d705ba2c9488a45479b6600d407944438a1201c4a408455247644b42a38443004641c4bd3844728321834144838d14da1d1a306d4810a12115491d85470886008cbd38447283201c456c82888a8f103431a445580e2006431a44438c6a52042848feb082a44b491d84550c0a4ddca0c97a72466110c29e85be88ab1424a40912d24760094bd394e50a8e01dc22a89ea8a8f52042848d0700e208542a3458192665e9c8d14547803248021a8c38b06a1142628485e90a8e181c4eb80250b025e9c43f84708b03181ca40910f0a1217a478c84dd0d4e4592284c5810c1a18d41f389330a8e0aec30389d700e20094a40813d066a0a247c386a101b20bbc088850908e11a860a1833113d619543ee460d85e216062a389d700e2019c309860d0d4250644ec8be317ca2a9c5b586870b011a865ee860713ae5204350460d8a8e181c4eb948100e2019c309860d0d43564409a8d368c1b2f8c5f2860d154d160606285808c1b031c34285808c0f105431a454780ee18d224ac46b092907663c881d90a8d172e3c7977e8b0f08fc91c454784ee4f7226dc5292811) (ReplayFast.packedGroup 6 0x56207801480bf02240da8075085a00642f492cd07ce0acc02f41b581121ad403880250c52078c46e86b70e4e195c00c93e108de116a044c2b300e2006422685110bd21b64309928126825c6c31a89f10c0217fc3b4878d06320da40178bf512a62ed415d8061050611e424189630786108c045844b26b6609c0449757093e023c09b82cd01720a4a09bcc8f189630bc97d8b4481731c4cab188cd188a311c595921929ad023e0da8713119e20e4047956315aa2a0a047c5c5188d017e22681372231006600c8eeb0042006402f863500324d042ff85c12e36204430086b917ea0dcc9aa8019268217fc2e0971b102218049409675011e340cb4d405f80324d042e085bd2e364a042f48635220a2fd44b640198812009429682370032017c010857d0e721cfc29e873112b200dc5bc869300e9017e2048019046e14b401285e9220a125c36481b90042281a00cc237017210b411b87390e7e256402f80710032103c91d8025049a1ad432b81e2817308dc2168629239e37840388019082a02e413c827b04a6528477b923f12e65a3a13cc573046d02e611b852d017108de01282370cd2210c6fa4237804a017c20785e9046e1e440d092332b7244b430083c11ad2022c614423780e2009402f8409081e0684bd3912d0512506491e83c0817b0c3417340b9804215f2043d3e111b9017e204805f28321e2c2f48025010e02e491995b92f4e24cc30083cd2e9e25b46b4828880bf1e2c043802501720f9c216840f00be02f403a81378576373c757811389ba3eba05ecf011f16440c8888649219102e620a840f0d461ad435c8629006e18e401980b91f164ecc15d82908173177420a83e700661982043c40f07ce445478f8fb32a4e21143f68a5721cd017ebd3842d247a021a00ad3a90d1e0054348402380be0bc4011405f804602e41804023804602f402f40238b6a02e42f380f5037604dc2f580211d0a044c15b9267003a0434011980726e61134529827b04f218d41f397650f5645ac19686ae822702e42da8e850bce03d40dd81370bd60084188827b04f2099431a825307ce4e24b888b17294211348b540bd817a17ac0a380f98772604c78084d9222d02f64c186670bce0994129827904f616d405c80f5037604dc302805b0e9a17ac2d98021017a042c0119591089a11bc0898e830da63fd205ec965038a0c6404b874d0aa606ec07a86130d9a05cca7287450a82564431a87ab2eca47249768939095e3a0c7de88e71cb20a845e1405f8b6a02e42f3874d0b664dcc00d801d04960adc129805f164e1b34038880680bf179c0dd92950b6a02e49b9801d056e017c18983190b66006c125825301ea04dc3a68553022603e405e82892b22294c31585b6826f181401082771ad24dcc94a8c39003a017c1c593f8817b0fa400d880727b1008e2f38015004600749b98cfd04f202f412940b98bd6179c2da85b30ba218141de813701ea1d3411b863500b60bac126828d0812126c8ac80710e561d3409b919719b20a5c1de828911724a3439583570672113405c95690dea2edc15d81931fea41346e7885f22050a361de86050b6a04dc39582eb049a4a341ab810d0c6a465c2f58021131e09e414680b9067a4cdc02b8418851b528405e8ce3103508de1de8cca826f1cac4564113999600be1f3802f0c0a4d0413d92951b7e0f9c01786050d6e4d0435a878d04f64dd4aa992df0bd60e7c94a9373026e00741de802112ce044c0dd831282270c1c3be81470e5230c2064c9ff0e99022635b80252e361e342f481e310224a040308bf508f250644e7402f81120f9c142828d02920c6401786b5004a5c6c35b8511012e1e34309802104f60a0c15f86d9145217a40f18811250201845fa860113e61cac0a0814726aa259419f847912c602e4211844b038a02fc11b82e51d9e044c24f829300da0322149c72b0e320e0c96a8713119a215429a93790aaa2a2a064c3b72342032458d82930df50ede1db81271c66372211bce5912d208dc03683b7024e44dc7084237846e593c96a433f828e05044b294a11a0648942d48ef702e625ca15fc02f07ce022435b874d126206ec3c688eb077a0a0c14681491d2e202c107428d805e02241f386b72d1e00843c6828523c619341598045028a0ef4475828c81131ad4044968f057e1adc3a682830f1a0fc43be872912a60afc04483e71a0a5c6c0178931073e180c19f976d254d0cfe944820f1d9e0cfa1f8c2bf0d6e06ea19fd20f05dd0afe044802f07ce5c6c01281e30c065bc41cf4089805e1adc3c683e72e360a1401291e328b601145f893c917d602242f481e3102201845fa89cf08f21b8c0424089850a478c01280450c6e1adc3c68bf128b619343a3874d037614342c885be805f0f9c01286b50d6e00bcb8d808910225f548968086811317a435a86b7004a334a017c6b70f1a0f9c3a38d7f005e494cb77801304f64f6a017c3e72e361adc0dd878d0e8e23ac017828501121444a44968f23c6193422487952442139498382bf05de2ea455387ab17821bc4332408987ce5c6c35b8d7f03761e34475802f050a3414a43968f23c61934316844924425d740b284e517522a9c5f1833f0f5500be1f3802f290e0fc435b8d7f03761e343a388eb01120a141f38d05085e12e4326828325121d8c107930705dd12e635b83e7004a))))) (q (q (q (ReplayFast.packedGroup 6 0xb44a7829d054341e410c8fe6853b276c42482af0ec50a4e52385d9165d09e6155945b04be41dc01f8293197a0da48b985df23ce1fa44148071051209341be82791d190a4e01f85d90432479c3f48829055601c4144824d06fa394c13cc17d06d5097e023945500ae01ec038841108ae0a2203ecf8b00fa40fc124911304be0894111930b1bfe425c13294552e8e052419882ff082e4164813425f9f160924889825f044a37fa12fc179049201f481f930b04e65e0a124c24902f244547c58037222e01f481f824d219239d444b87e71152097c351827b0cc64ddc22684e5225a228c5839097221a052425f910e84bf00dc1248635082a03e2124cdff02f2445401b911700fa40fc7c590c924de1f8c40682212232425c1328cfd252a04a400d82f305fe418414e833904964f144aa97a682f301f4127903e80fb05e403e91150f160da484b8f8b042a088c8048dad222505e67c5807d222a0da484b86b704bd000e360800314e24efa03ecf8b00fa37fc0bc8221212d05e67808179222601f46ff82251f1505e618c82490c7e3e2c2ef8613006e445c1718d1f0fc61fa43f391bd105222a411c90c92e4e1e841b3868702f20bd203ecf0100fa09e401b828d829203e213cc2491f1600fc2ef90c905ba479c3f191bd1d0239d431f823904aa09e211ec149047909e60a4930b047b3f7c4cf407d9f163c0401f82490c7e177c84b82d723ce1f8c8de8e81047a39d403e8279004a01147c58f01007e425c16b91e70fc6203488b89e3059e44348308111005a015c6ac424986720924146829313c64434178926685273c04146911704920ce4266910d24ce0cc4a41428d84920ce401b86cb04f2425c17294c1261509e67c5803704bf088c8894249a0c20cec864424780fe2fe4a924237802a0542114d343281e4c3a102c7a31d5613647cb41f987223cc20dfcb7104022eba0dacd9d1eed06864b58cc282cb05940d08f2105be367a0d0c2dd05c2370a0b2cef310760b8c6da415f8dd24ecc364834081731bdc21b408f9dde3e1a03ac729087101860628349144e097c417403780e2010400a85e9006e01840a8810708e601144cf864d12be27440ef88db0d7205943b94061806e17a403086030c65018601b85e925be0054020815128b60184804901709ae3b12030c041002a054400a8041006e17a44e8807500e2478ca2d80252e3618d443f975d00c101d6083849a80c317a4319860112aa005435b971b0082150c22384e508520d148564037802a01040a88077081a104c0398107004a17a40d0931100c2023c03a86b90d6a18a494f88430d8e00dc67092b712aa4a4c12489e1005a09340fc8a130c962afc60c85c90ab61b542be909c80eb01c401281a10bd20194bd395b900ea204494988db0905023e020801502a201cc0308071020e17a404795b900ea09d4102408f808200540a8807700e200940d085e90d721ad431488430d8e00dc35f802104a637d423791d680c317a449440418bd201043538060810f00940ea84d114aa3ac2030c0410c6a0f9c2f48041259a01c41b48319002a184c499862f2f4e56e430192b52a362ec415d83350b420a240438061017e06c40df937b04ce03741bd806700ca01dc22d844d0d8a025c26189590efe3e1c5738cab25c231b463782a118b9021e01281ad036e4a1c058837b00ca01dc609847880c30104038893317620cd42f492cd2b72236c00a862f0c0627ac030815f08310186020807112662ec419a82890bd24b34adc82750482236c00a862f0b4216bc15d92b50c0600941b4858106da0f944f44041804206d4372802505ca01843af824700c218a40da86e5066201c4012875f11ba1c0c1b4808726de0a0c18c80150bd21b643098041011e31b45698b37181e08a42be8c570172027c62e942f0f7a493cb86827b170908a614186130db2005418c8369036a0aec3728061004a1d7c19888dd0082023c043802f089a09e413d81291c6621d4804408f80e20a0c030936f0c261b642f4801506320da40da82bb0dca00943af86290662237438180410b721bac0438553005e023c11b857d089a10d413c81e3063231646118c65181609ec0948b830402345c40288090fe2231c42a82290e2656a46e784c11d8109e600a949102bd08de2dc88dd0dd6154c012856f0172078c5998c5318b2302c04f80c701da1ef4927827b2e1a2e0a0f1c7830e1e4b4c2cb408f86522b3a020c8dd0dd6021c2a9936f00e201042b781e30e42023c4b489cc83c7462c5b08c9f15e24334184854d12b902e621e90b680831bac2a9936f00e201040e7808f03c620dc90c80b92602433487041e3a42a43341c040b98faa21548c58b61187632b497c84c12b51023e49e8ba31a2501063758041011e1c844a18a8a811f4b0c5788ac315da3bcc9a484c10dad0106a59804115e101863c6802f050601c40128319002a17a436c86132e3618cc5da80610c062fd42d0872b10fe145409b808f01722b144a18ada836b17a4a8d85e905060cdc0978a6b0c5200949d981e28113177c6ae405fa0ea411c8ad916921c2182c7d64019818e1a14923936a802b005402f8019046e10b4044878b036908de0da8629004a08dc2e181e2846f06d400a805f004a00643af824d0c9506d615985e9002a27c49a0801900be5c6c01285ff10220da4044c24d0905) (q (ReplayFast.packedGroup 6 0x1fe02780710292516c12a80f101aa0aac0c0807f011a134cb6a408d85f20e8203fc3690526011c12a80f101fa040408180d9054241cc4f580570d920dba027c04728b632f402b807b0822013c046949100fe028c05040d585ba0aaa051c0a30446134c8b340a389a642b2050c5ef1dc90236a2d8cbd0e1224d203fd16d044642ba027c04728b632f402b807b0822434a00bc00300fa005c4f2968f009e09ec4dd404f935e279200bc00300fa023400b80371f6a09eca4a82731f59012601b89d8802f36dc0198255202609947a88017009e01247d582bb0f7e496c4c1825f089a11d42358faf0a663e8a027cf5103de0da47d98eaf1c8e549403f87ff0f7201247d5839902061e9403480a102fa3dea024c2bb13161efa00bd01304ca3d440f78fb11b6e0da47d98eaf006609540248e472a4a01fc3ff87cb002e013c7d580d50146040437c8f5e81471ee43e580a30f4903568098395072e3e647d1925b06ee3d7c4df85ac8147391c034811d1a3626fc1bb8fa2809f36dc1cc81030f4a013c7cc84c1014a07ca00bce472a4a46f445387ff0f7201fc0f785d31a1611348f880a328da185c072806901c605dc0bf89bf08ce3e8c1cb87a71e4a1e9438d80ff0206005c29c40499ea20da47d98fb10ba6012423a846b1f5e3e8c46091bd114e4742024c049051e07cc40782731f690236019800300fa02340fb901304ca095406a41f79b4e089478e40d580260da40f8863f0bbe404c06a81f71c2e07f48f387e3237a373411c833b0672377417f8cea83fb0b746f941f786d207c4112917503ee0b7487241f78be2177c8f3926b0fc6366c8de88c1231a07da0f8d36122e5035668f87e711520b8c31f926b1b3649b4226828f09b207ca046c00300fa00dc046827b292a5a6400880d5042e136480f40d589b2385a046c5eb0ee1015698481fd22e5004e82582251bad00466d38eaf042e3b12001c02500fa0154001808d01aa004480980370bd6103c20289d92d32004c93182832f4e21fc19a8938802700dc1b48a0f0d490046046820b006e373499487bf041a07c4008880f00264a6ca5a4013889a093401b836904421a8c35240118022004c91f85bb05674a6c12541f1811a0354105820d2e8e00dc12693290f7e00cc0dc8d3105124a7c7ea90c503e1088601982211c2a36dc95e8e0a844307dc11082251d5e3ecc72385d302fa10ea110cfb1257a45ca0f8c2890d4600dc99481f106d2080c3d583e90d7a0044407844d044207dc1598fb122e618f404442b3872e187c11286192c3a3eca110ce131c2a36dc70586191a9d0836094838b071a08345268cb3065e1da2105c08d0252082c1c5838d041a08d4526420d812208d4304420b81aa023410585eb06d2283c966420b811a01c4144836915c50356046836901aa404c10585b10be2083411a807115c60a22105c08d01aa404c8d88011041608d41b4807107d1035606a80132ddd0356012808d01aa17ac01b86332e3618d412582830d6618041a7895481ab17ac96f408dad1e27942f589af25bd000e02a807d011a000c01b89e480075a3c4f2955301aa088400197e3211508865b990b281ab17ac35b830e8007058417889d90bb603546d38dd71b6e18fc0018ddd0f522e9a06ac16105e227644f2803301aa09cc27c8fac81ab176c8f382210fce3b9481988a90c7e000c2668cef20a642ac226948901a905867da8e17044242d2046c05500fa023401b83690e9a17ac0b0427389b23aba12fc0e123b1093e17f838b071a286a046c07106d2094c0468cc90511043605d828f031d0236809838b046a0e3400089c880ab01f4a2d808d021a093c0a4825f2daa0acc02a83690f7e516c0a180b104e601c41b4847b0512498c19a893b19a2143438b81ba8567516c023810d049e0524012825f2daa41dc1b487bf055611ec038813d02860acc14482530002498c19a896501ee00b423a8939217a33442558181078d0ace1b4945b04e73324129425f86d2516c5fd82b2849f05b465e410d808e516c086825f197a093c02b841100f5097e0a4829d2da90436a2d80250a22093c14e907706d21444023945b08f6097c038813d028609cc144833704a6322c4b287530ce6050c09e896505ca0aec0388369008e516c039802d01fa0434084897b0d2a60a424a8db302ea0a4c13cc4d91f6909ce28882ab08f6498c19a813505be0b7449c425f86620b7c15582dd08f61444a04833100e20ccc144975d1271093e12782ab008e516c65e8ee51eda40cca2a805704be00fc16e830b00f61a8c142814f03aa1e2c22d90b3010a1134921424f808e516c4778bfb00ae097c03d878b2f05023603e945b011a23bc1278272811b01f4023945b08f609e47b68eaf1f323ec40a48fad056e3d04167808d05bf516c7d8932905af3ed44ec9468811b05247d683ef05ca0cc47da84cd0e0a3eac71d808d29050b3e13c8f6d02923eb41b4945b08f63abc3df84c11f560b3c17785f10d9201c447d8941124657eca5a861b11be09342c6828908fe0e2c1c6856f18110b3ea2d82cd9f6205247d684c11f560afe3d587170e0a3ed215bc36928b609ce13982b3af06097a13cc2ab28b609e416e87bf1dca0abe83b829d85fe515213cc2ab008e516c13c829d04e6093cbc1429d804a32f483b83691246322c126814311e205f414980fd0202) (ReplayFast.packedGroup 6 0x3ecc00182230cee42cc30986770a7600441d18613011a09ec11e408d8cee4d82008c205001a09ec33b83a30022279480981f103ee554c22f84891b9e0b746e640118022023c01b8677040a02342708f1e811b117c0464011811e003413d84e114ea554c008408f806e0e8c006827b0cee385cbd7808d2c4a554c468408d93b2373a006c23b050a003404783e71a0a1934a2d874100fa00dc33b86a304e602347578f211e3e0a4426480a90c7a3c5c77e8f12811b023433b86a309c245dc27084dd0522132c8b8863d22c63bf48a7423b801a023ca2d8215874a01f2047c273001a08540a4823b28b601f401b8677011e373c26a97ae84e70124006421584760034a2d807d006e19dc10a90b524023d34845421584760034a2d807d04f64ddc33b827305b2373c10a842484e708ec006827b26ee00dc10a901e84770034a2d807d0cee1a8c1028fb31fd6342442088a90cc5003611d8149001a097e75782171f59003633b823b0292003478f821722d10036006820500ab117c001400d801a08ec0a4827b00aa3c6412f82730005097e15787be80ab19dc0068017047649740a4827b00aa1efc16e829d2d85015610280550fd61ee412f8fd702fa0aac03e827387ea373a12fd52d148d003633b82051f6245cc78e90e505ba05f40068002802f176400b423b8cee32f4106cbfb2f05082ea928f50840b08347488e47000608141058e888473252c9ba411d87ba0472110c0710c99085e26b8002841b000c2708e348417135c71a4205802a3a346cd82230292397a0dec37d037a3234452856506ca0d848c581c397b230b435896e0837b57c40388add013e0df40e1836506c22f6461686b12dc206f451341c3abe201c456e809f270a06f60638c7d03c257c4648837d065a1a9406e81bd02ae0564a0c89a7185a1eb40e541bd81ba01c456e809f03c211341be878f0ace501cace8bd9185a545411f93f70e561ac40e592e5037a070c0db89b3129207044cd814a83fb027c9dd41c5ae460646648828115ba322499a958d168631e493d8277039206442af8319171a0314aa591ff17b2305408d88230402154461687d30f9e205c927966707e6096a048c305012207120c8c15b2e4632220bbc1a1065a324209bc137063206840b9c63513c904deb70831900ce08344cf813702e62ca40ca893482e701c40d0817318962b146248c4102ee61720b9c07103425b8418c81912be2073c0fe983f040a0d841c388370f8a49e46024137adc20c6406e869f026e264c10b413781ba01c4b70820d03420c641109595234a05cc09b8fed18962b146248e3f2df21b646df4137a34a0c6410281370e4607f41b08563274104de28889e702ce04da0b9d6e1041a0884380869f01ba267c10596e106325654038864d23c60aa40b989e710b9088634f80dd2dc20c6410bc5fb093508360d0863511dd082e8c38319032e054c1784137865a04da102c32d185d07f61968b4483df1bbc0e8809f0aca3f2c0768227034a069c8e385ab0aa10686b7091870cee0a1418c827b03de322c0d09221054a27948f189df26e907be18c9187004a1f242f482f083435b8433b8319191648844f2899f04a506461968ade82ff15b41ac41778392073c5954155929232f209ac23b1b4d0476205877d09fe03ea087c67d11d9040e1d1800282033aec84940ff89c2132478b40e381c601f2003d1ab000d03c6236962481cb20fc270929681c715fc10b8e7d01f2052447940d9840a10ac7c740d5842a374a051cbd51f5902362708fb480ff0e8c0aa85dd0bae00dc8b9407b8cf617ca02fd65d0d51013e47286ac808f25840c8810f0b21005e2e98fb28007000c12a80f100fa005c027805f014609941358f5100ae11ec023807b0822463c7d6945b1d5e3dec046807f1fa63eb415f8fb0811b015c23d804700f610448c7807128b63ec47cc85f7072a0da4046814313d63ecc7af816f0ba618fc080833b10264fec35e844f1f55028e03e8003002e017ca2d804f1f623abc023825501e232f41b481491f663eb42e98f7b01463d7c2608fab028604f406a82ef0be21b24a318073108e0f4422682671ea2094c539918d1f450356a2d82cd1979028e02781491f5a017ca2d8eaf014611ec7cc81491f5a0da409a8fb105ae0afc3d585f10d963eac31182f709da5e0c5f740a385ca09e202fd45b009e017c65e81491f5a017c757804728b611ec4ec87bf0be21b2c15d80a301b21ddcb0340a3822201fe2608faa80bf3abc12a80f100e23dec3df82d3011a3db2027d45b04aa03c4027807100be01fc04687be80ff035483b405fa8b6013c0a4807f00be41dc85e945b02925b5405184d92652423a051c03f28b60da429d85df23ce1fac3e581492daa0a842d684d9211e5244478817d0555017e23d807106d2011c12a80f104ca09ac02b89eb231e050c09e886902de028c02f8f1f1da249ac34d8e3480bf011c12a80f100ae11ec038826b13d605bc0a1918f011a09941b4896b00be1364260916322c24114a48926b1d0d028e8b28f1b098225ac8ae407f809e01c41b4804728b60954078807f20ee3c7478f826504d6015c04685d91da227ac0a1813d1dae21a43df926b1c6a31dc256844d1e2629cc155407f809e01fc2a9847b0292011c12a80f1014609ac02b89eb231e050c0b781a0814701fca2d84df211d))) (q (ReplayFast.packedGroup 6 0x27450581532f150276020933501ee404a043c00b11d2552c3524061a62251e417286e50dce0074020800b00c224dc03cc51503e50186949800b008a03dc4f68903049a1a9425882f7010e267c362405d8d0e018200ec079019a0b9437286e706d206bc05b80ab049a02748cf83bd003a034402e83d707b627fc92b83131e7a1bcc32b40d1a33e0dbc28787270eea034432b89ff0692495a04ec079019a1b9418d982700f202dc06681af0dca06342b989ff096e007406f84fb02a609bc01d809c81bf01e40c78079019a0b9437286e700160da44f681af049a037c18d982712064a4c4f581490e721cfc352826f01ba298c19f40df808a0ef4aac805313fe034203cc079019a0cc407b83390082037c505901281bf037c06686e70dca002c12686a505ee03dc0208153063e4decbf4940481bf4a4c066c0cd0e56002c1b480df070e1b2c19482b5049a4a340dc82ff06ae1bcc93b837886af033406f83870e56093403c88b881bf1cac1268356819b002c06686a501be03dc19c804106661da415140cd84ee0cdc19980df065247a403c948b01ee1c04020800b04da054c18f91dd0e2e10841fb80cd1b990c7e18c8511051e14ac103c07d1aae3c7426e916c81bf0da406f80b70156024413b833703aa522c103826b063d024600580010d4901c60388090804b00946b9403380e200ca1dec0251475057e012815e877301c441a43b780e2138a073c07101cd0e860388b6c81d301c4074409d80e202721ccc0710b710e5e0388658872b01c4acb4391804a19521c3c0710f25037e03880de870700947bf438180e2116a01dc02500750df603883de86f700944f04377804a1d621b9c07114650dbe012932686db01c42c6436b80e228b21b3c07125a90d660388c76869b01c4b224349804a241a1a2c07124fd0d060128950867f0094598433d804a34ca184c071061108ce038823282df00940b7433b80e229fa19cc07129410cbe03894f4865301c4681431f804a1a2a189c0250cbd0c460128636861f01c4487430b80e2242a182c07115450c060388aa485f301c4556402d804a00b2175c07115810b7e0388aba85b301c453c42d780e22a52167c07115210b360388a9c858701c454b42bf80e22b2215bc07115e10ace0388ac4855f01c454942a580e22b6a150c07115c90a6e0388ae6852701c4577429180e22b42144c071155d0a160388ab6850301c456f427b80e22a6213cc071154109ce0388a7a84e301c4559425980e22a0211ec071151908ee0388a7c841b01c454741f780e22a2a0f8c071150507ae0388ab8838b01c457941c380e22a7a0dec071159506d60388ace834301c4569419180e22a1a0bbc071159905860388ae0804700dc01140d59b5e00dc0b08df101aa370a0b0cff9036904a631f81eb11361f843f1880123721cd2048c26502520a24197838b071a09c4304809081af02fc0d38cce8153324406b8b43015231240b08c8d0a42158c92c92fb2ad6070a0b0c0d7168602a462481bd26b631e2054c0a915b1035e6489335191a14840b080d7191a049c624416181ae05dc62440d7b08e02a60548369063201c419a833115ba31246488c15039e344c419883710ee486406b8b43037a1cb463c8c8d03c20d0c2d18c890a2214a40b040d7a66a035c64641618246320a054c0a916862f6418c8071266a075456e8c8d03a205841998c91182a1b8429086f121e21e4446697c52432285c644416181522d0c99a8c8d0632312406bc2630e0e31e2054cbd901520d94624828115ba07241b18c2d04ee2e341b497c90aa6035c28881491922071411a8a25191a30542ca8201063d035e5ec80a906ca31241c58363185a0da466c80d701ff1b2c14083332c0e193487d40d797b202a41b28c4906d20d8c6168cd900825deca848e6f19220644290906a81532f6408d8ef281434ecc159403f828627ac1a68c32806b099c11f8c32802f1454b6a401181fe3e22006c6350017035c005800d007e028400183a3006a27642268dcf07ce0ee44cf81490ad639f2005c011007e000c33b800b1e3e13848bb400b800600fc4ec824d01ae0a6c3f388a90d4624fc054827b007e005c005917102c2453c4958129011611bc83889548153000c14d87e711520e8c33b86a32e4e132433186390c7e138405490451a3257ba06bc03f01190286161800a811b15dc00140118006002c01b80110aed022600183a301f1005e00b8002807f00dc005401789ba002c267876b002a3c62005c00b1f62439400b82dd1e39005e00b8677001645cc825863f1f621a8c00180430111005e0058fb1049a005a009c09730d5002e13d800b002e004c309803f00060e8c050823d20ed00fe009800b0c2607da019c04507ce40ac12c40138006002c30980130432135c0198cbf202d00ce33b820c8027002c01f86130066023435180131b9a18fc16e80888067093400580178022000a005c033040a184c0068db70cee005c7bd8eaf02fa000ca3584e107f25fc410f8fb5108a3d044f284cb00163eac06b87be806700cc00183e70c260e8ca838bf12ae100ce75780030066023e26b8fac8067184c0198db7011a09347a8863f050619dc35181491eda068403e932d011d068620881a08067000c3098067006602341268f510c7e19dc35183a3011f19ac22680f301161e34846408d8cee) (q (ReplayFast.packedGroup 6 0x78429496e50662004c61f8c570c4e0c6426d83bb25122b1c03680d702762e044fc89fd18aa1e04c2e96f3189a2dfc07081ff2f62013c3fa87f30fe21d743408683105a232c45a870f07fa0ed42f081218dba47da070c1cb041d032e02380b1158e171cac38c4d0776315c9b78c55019653a206bc0b10b1e00c2023c047026202c40f0851118ae148c61f80e100ce0532023cc0718ae035c05881310a520784378832501c22664bae8c3f0c4e02c499a813b17022b1c62a80470c6a5bccc2e909916fe31340ff81cb1e5a02d418940e181624cd409d8b81158e4dbc2e38c5530ba313206bc0b1158e019c03693a5187e0c649b785c718ae31546268f330c460d4a058c00b18ae3a840588c528193095414740b1958e566444988b713f227f462a8623122e4044b7c86810d061b7c36d91f6808f31543c08c568027004c0908bc880273efc06480d7060a002c5e580b1160604845e485630452108c3c380c7090a011c00183a3002611f2064c0b1160604845e4856300162f2c06b8685060a072406387872a260eec11480c91782027c6de820500ce0384309947b1cce114403e4121a77203265df80b11606035c0058bcb0f56188406497291791047e2b1986a81af2f0c08f80d706322efc090800b02562f14a0c8993069104ae5df87ab09d60c64090800b179618841828635162e01b4a0c85fb1c2504863d5800b17960c145b380c50d0e59ec45d87c501622c0c0e48aab01da2f2404f812081af047c5e180d7178a14acb668b1681af02c458183190f560a3c06e80d703c214b458b8473134d035e34f86ef07ce002c5e583051792160c28d8891112621dc45b9011122e1a0409580d700060e740c1412b80162f2c1828bc90b06224c3e1888f0fa2224443b851b03dd047e5e1811f0f5604ac0968521179104b62e38517178904ae18280b11606072408f87ab00162f2c09580d327722f22069d7bb2af61d74069412b8016188c5e5411f8f562efc08f80c9819204869ad8bc081931134064411f80162f2c0908bc881634cd405840c9977e2f0405bc3a5000502c619f8bbf019216bc08f833f177e075406480b117920c140058bcb0f0e154c1c180b70c2204ac1bb80670355047e064833f12ea2efa064cbc9067e2efc1b583050a2214ac3d58bc50f061664448888d1126231c43e87c3023e0c640a094230db203244a3812d0aaa2f1a064c09730de0322096c1d5128e402cb04411f97920cfc5df87ab0f0614441b58599112221dc2958bc50dde07540b9812d05920c8c0a595cd023e2e9427a8123093e467c5e3432397821eac00580652f6a2f2c10286232f590b262958bc50a220c140058bcb0592019c03b8073027e0ddc05f818285930754ae6837f174a15c4191412d812e1eac2888bc9060a0b240ea814b025a04ac1c1433f97920c141ab806d067d0d5e01983e703aa1444b7289b4867f002c1828bc906d60cfc5e18bcb030603145b3970728410d265e5862517920c145e583bb0f0e0dac036851f274d0cfe5e4833f295a0c1219fc7830f550c7e49c83270b110c6e8a486a4862f002c5fb405d8f12017218ad35b07610c4e7ff84d71ff50926124817685fb1e0c18b41fd839207f2064c1af01910b8e1b496dc851f002c35242838e5623520fac77503e908561418634840f062c93b41f3835e48ba0cbc6770d75063e1b4854e831707cc0b94167a4c605ca08ac1150ef904d62da87fc821b0b5407b40e381c615a2019c3e7001618d409a810d020600cc0c7412186d61402086c3e70016043499a81670632065c2a992ed0c4a0c4c0904167826a0f9c086800b266a075408183e706320fdc03e822100660bf480583f509e247a4737413582ce0f9c005863502921c1c1d683e72ee6029409a416787ce002c31a81490a22043418c933502e604840b3818b1a6a28a43a6418b80fa4a5c26e8e090af62f320b3c44d051e0852090d3350f5605cc32981970aa64bb45e681210c425ffa09ac135074e0b8c1e9410d8e0e0cd400593350c6a0c640869827032e28040b38511051e081a0b3d335250e0bf45f8899f06f21dd4a028514821b0cd400593350d4a18d418c817303aa04340db816703161dec49a857905fa0c4c7c1920d00050c4e10b8f1c85fb355c8b3410d866a002c99a863505760c640b981d502ea02cc1be80b7021a063c7ca851112e6355c1d08fb10c1a3c7217bd285176d0ad6211853484df00dc178409d861225a404e8398849312840de41afa66a05ca078c369032a2792023c1732f1603c40b981a50b360784294878b020606bc1b48e7d008e461a078c173034a166c0f083692469011e03e8011008e116406f80f083f7373c86c41af835e05ca0f9c36924f506be3c7874326a906963c589c5034a05e633e859f02f105ce33e8172834b0da41fd4183a62a5bf20b9c179032a1e2c33b836902e505e612886770f1608144768179034a06bc03280210c8a0bf40c1839f03f611746a541af834a0da486941a58f1609449b8878b062a1d0c0c1873d0e6e17b433781a48307081472690e1030645920d2c33f0a29063690e81a530d503c6078824881f3102ca0c40f7802201f206fc03701be516c07c40df8016181a068d23b198e44b2066d3b3244902ae13686a480c3018400e808702920cc429794790082270204ec1cf03ed021e99a8339010e) (ReplayFast.packedGroup 6 0x1efc1fa87d9007e42c2031ca0300f9012eb6a804b0f7e066a02cc3e30e020a8a00dc73f0e72002c2b793b3003a007c00d808700b2018c09c852f0a2a27da00dc44b00360f82028c48d1d3e543200fc00b0e86007c028846f126a404a028c00b08ce007c210801d0e721cfc1ef86c7022a615c147401f803a0164005846f0ade1ce439f874300a20f7c363825323fa52d41e58c35003e52d403b87fa80a30074205800b0af611bc233856f089a021c39c873f0e86154c129893504ee47f4134823f2df632e4028869712320f9418f814a80a30f9c96d831900a2396403c89bd1f4d01e60a583e480a301443df893880a326f4a598012803b005c005846708b215ec237856f089a021c21187390e7e1d0c2a98f9504a647f430d9419048608e400e807900a2019c36c809503e20a04290956b05662b6411098570292581c4de409581524c3c48a888d00fa1d0483281ed17122bdc5c7887d0752415434485212df220f4253871f2b6101e6033845900a202a4180891516d1007612991fd283208c422c8423003a2f5c18b8bf3161e2dbc17c9275101221548ef944717d9007612991fd2832116400e80511681007622c801d038e0c240e4923529860a9200ec25323fa506422c801d190e014620b803b828a05241c7828e803b5064129823108b2108c00e80a9054a2e2c93a88090faa215408291df188e320456c814919a10076a0c82530c3602547ca84590846105c00e801f872241b200ec51102b6046c129823100ce1b6405e87412c0e03f400f91df0a6e22fc253875b0e3e00ec028927300390146402880910e21f5427481851c4e026478880511d9500eea2382a0803f220444188710f8622dc27384a1003a46741498733056d0076a238b98802f002c233846f0ade021c39c873f0e86094c8fe861b0486506420d807927fa2d943ba82132025002e043873f011607cc00593b3006e005ca4883291a2248f400e941908b2106c054824d1a7647a43df8b0506022f3c5eb891316d1007601b873f011607cc00b949100164ecc91e8d1106721da42a2848f003e10841f1801d02a1007e4b989e4802f1d0c043808b0a7a002c01b82530ed2151405993f725361b2c00f8017007601e407d93fc817304ec08d8bce80f314bc03c403b802e022c005854501664a6c36593f70e8600dc01d82530ed202e40a980fb8532404a00bc087003e022c005854501664a6c9fb873f0e7214f401b93b30472005c08e80fb23ba012a00bc04b16ca14bc00b404b8442581a00fc08b00161514059929b0d961ba42f893f70e861cfc39c80370076094c9d98447003e08e40258417017a022c00587690a8a14644f3849102a502f6156802480971b2c9d9844701720f2c61a86470266009200fc6cb0dd217c468e84210406007c08a848f00961fea059c7430e7e1ce4043808b001600dc01d82532766111c2a2861b0496466c05c826502a61b1c0cc85f101660f2c61a89a72026050c0a2831b123102ce2829013028660640aa403b812a094a005c0370e7e022c0f9800b00c234444f2400b8dca1b9c04587390e7e1d0c12991cf256e00ec462849b2832186c0d88fd905ca48d4005408b82ce021c045857d070e0184173408ba76653949128087016615f2043c3f9010e49ec2ba856d19e24cd439f925701160ce49128c290b764ecc05e830c810f15d42b683f9010e03321fcc5750ada059e3a187608017002c0b340cf8016033a023c00b008d02ae00580aa80e3002c03840a9801602a205cc00b017106fe00581be80cb002c03243f780162a6a1bcc00b06f10fce005906a87e3002c6ab43ef8016178a1f4c00b1fd90f7e005843687bb002c33c43db80162eea1ebc00b2c010f4e005899487a3002c96643cd80162c421e3c00b18790f0e0058b708783002c62d429380160a4a148c00b05210a260058288847b002c11e43bd80162cd21d8c00b18190e9e0058c6e8743002c635439f801630921cec00b18a90e6e0058c668733002c5d041c5801607120e1c00b03850e0e0058b9c86ff002c57e437d80162dda1b7c00b195d0db60058cb086d7002c60e4357801631821a9c00b16c50d260058b92867f002c650432380162f9218dc39b08e10c36005831a817b02f410842999fb20c3414c430599b21e44199897c85d30314060952285930db44f541639e9639c40b142b1805e597c35880b484eb1594158420f865a327a0f7c6d50005079e06180ee832f22c48ee417f80622cca0b3d5150d49052e49c8ca9128a4b847208c6d0a26148414d930518c50506b8f95e104e904b60ca8166825700dca4480f682430e8c22c40e18bb6048206bc7690f31032e93d8344808f072c352402f81ae154c058802f1842013c61f8047189e315c313851d01c215b462880cb05d2301c1988ae90bf6002cbda806508b1038698880b081af5e2c058402f81ae02c43c7804f187e038401781e7032d03860278c3f158e315c07080d700da02c499a813b17023154c2e828f189a1ac42a540e1808e05fc05840d7809e30fc05880d718aa038462b8627019628dc62840e1aeba02c206bce73009e30fc3518ac700da02c499a813b1702011c6278c570dde1474c2e9099189a115435240cb802602c499a813b008e313c2888c571ce61b8408d855d094221ba027d3b90161011e05885292eba011c06587010162)))) (q (q (ReplayFast.packedGroup 6 0x8fc80980211cb102963d88db70147117c6e7408b80c60254031806700a20f9c18b89a513520be40b98013051e1e2447387b10fae5bfc09e807700e609544178be9017e030c1bb881f13d62c3c1c8816f013e026c5dc8e5917e62f8c9c09419070a101c07e824703250146031831705f22f5c0458625012a004c14780330f12073c3d887d705ea2c3c4e5809717d21d6c0ff8051039608c44108bb8812b0c5c17c8277066602545b7408b97ae01b417c4063862e0be40318deb01162dbc34380a30026073c47382f5105e493c22140a381162dbc031831705f208d404ac1871759024eb81831c811709dc03181510a220c5c17c801311ce12bc3d5406380c62f5c18b87ab0c42037c858407580c637aa02cc3cb288d01461b48252807f43940678ef280570f1427b4011a6b64c443c793550ada4c4c13f805900225dcc66a8cf51f563834112812b21b500463c7933500a200fc015827f26aa15b4008808b003648ea008c07d065212cc00880cd00e9022e896923b0b3a022c068896b0b8648aa045c92d0b4e01f2015d33501260ca419c810300565c8c02c80510f1e4cd413f93130966085404580d7012900ae99a805102761e3c0178b8104fe4d54989856d068a00ac73980a3128a20cc19187ab21fe2f7a051cd132cd20cfa049c1e1012500ae0b08c95193a00ac5f040938f1e16942b6805900a24cd413f931301263354a4380a519ea40540454093801a024c04a80b9179e2f4c63d409581ca01f2049c13b2ab6022cb41929702fa0812045c0b918ea31cc2508f1680b301443c7933500ca078413f935526224c4c0a48bdb03b604fc22c808b00b2032a045c965069901663c7931317b64c449aa803f2476002c47f9071038100fe1b48ad9021e01440d2878f03c209fc9aa93130e7600fc328845917fe076c95840518f1e0144171935480a35e2c9ad85cb0f1e4cd4028813b01261b6437286e701161ce4aa5827f26224c4c0178b810a22016400a809508b231ec57580a8812b23141a089608127028c3c78747052e4d6c02893352a9609fc05a84c31209014602880950126028e9ad878f0e8e1c9414b82f126260cc486383b2812b1e3c3a3872726b6172c678922504a5024e3c780510e8e4d6c99a923b06520bbc1788331260d0146bc5935b0b964cd4372808b00a248ec19484b700eb01f4af784cb09f90146373878f26260c52007c09318da0ee40d083a7001e15bc0288b3727464db462e8423018e12d49a1851110da1f1c0769279012e019c78a4051801e024c63681a1074e0254049800f0ade01d4051816b03420e9c63681730e9a1bcc2b1930f11261f0c9eb8b8500a2019c01280eb07d2003404b81f880a331b40d083a7261e224c3e181b9036e06b40b9814d002a02c41988c01126a1eb404b849b00a102c60db81ad029a005479b40a3874e024c63687870026028c0ab81711c82046c0eb40a3801e0e9c0498c6d0342025612b8bbd084631742b18228801f003c4818b36801f0e9c0498c6d016206844898b852a2a309c0498c6d0ac2068404f83a7077249c444781590f0e487408c81171226224c45b87c310c6224443b8531143a286407691a903fa069c06080c300ce31743ce87a5001e1e7c3ff80950cba196ca91843108c60e8c1d284cb09ae312c05186ad0c26339c2798c63079614ac20e40a3911a207c4488877143a28641d3875d0eb61a0c27a834b0fc2318c14a83cb0a5650246074095a4e2223c43192f30d0210c4232409383424d6c62b9335166e15b404f83430f164dc437f8c4a811f023c7574087903a3cb203cc06313f601e401d84810f6d01e6031803b1eca018c16d87b680c700ec0f7405b83925efa021c07d0326373c105403b832a0524021844d082210541f3813f028a021c012803b00c601e403e805b197900ee07c803a811b2b641474087815a024a02dc1fb05760af43b4805b021101e620a8149197a018c0a2852b109a0b54085826b02d9018e29581950292010c226841107ce01e423e848300c603da03cce8500fa373c0164043829206540218205082201f420a83e715b20a3c12a80872166342441e91bd00f1021e2058ad9051e50640ca8043082210542888077027e01cc296808708a6200c65f4087805e39cc60c820f05623b341bb4079aa4a339481940438292104403e802d008601e43c5840b07ce0a3c12a9419010e42cc772824d2066422c2fa82dd214e45ac92b8e690a7a4d32043c40b00f20a3ca0c802d010a1e2c208841500fa0f9c04680871dda240492b408d9b9e0c9c0174087844633a203cc045027e0514000835880af1e2c02b81a506d205e41784057801a03c2016c25f00ae102c0468eaf002a00b202bcbf101be3abc016cfb104a2040c3098459042e3eb403e83d5011a05247b68461197a015c295813500f220f44068113008a015c09f814512ca00b4046894b00b64a947bd818902120bcc1698fab053e3d7a03ccfb300fa5fc407983c9198e4362031c53d198e3ff42e194cc80b314b418a4051a85e3172025c623015100fe3c59187031d007e365833728e2293cb03903120ba0e341a793f7072a124c08a40078c7a349c00391ec803b5064147401b806e002c9d9876908de119c2b780870e7e1d0c00e801f2e7a01440a986c700360f8c27f87010a06016412982110096018c176807d0146) (q (ReplayFast.packedGroup 6 0x111200ec521008e0074065828f077606f49a981770492155451c40058182011c02a862307ce1484b7e97bb2df2224c34086830dbe1b6c45b901101c247dc00291ed000503861c9800280ab1584060862326560154060862303a2038429080d281c303048d4806706320384288815081cb0c640d440e18c465be418c86d90085008e01183d0806306d40188c59013a6172061c1d104e9030606080c3077a00441d383d707420a440238a49120604c4383806700ee01cc4d181ab06ed030606183bd00220e8414881d1051e504c48180c08187011c00883a1074e0f5c07080e507a603ec061801306320a44290959911261f0c0e8983f01820a4493c8fcb078200f401740fb81ca0c641ab86ef0186004c2b182910a42566444787d1112221dc0e88227245a1b64c1f80fb01d103961ab86ef0186004c2b182910a42566444787d11122231c40b887703a20bf436c80e901ca5f2ca1583b10d6203ee1cf80c102b215bc1ce80630aa2069c2d540e585221484acc889111261f0c43b807506620ec4091839b1f9615bc01740e1808e00441d083a707ae030c009856305221484acc888d10fa219440f852b01c20c641e995672b2a44848f58051281247741cf825505160f041dd849f2b52031c243848b0eb607a403187a681c3011c29583a700220e8414885212b32224c3e18891118e07440b990ad06620ec438e83750db206ec9d695db07821eb406389d501dd030e2b182910a42566444888c710e20744195811b0dc25944273871106ae127c375976481371484a05872c809b492c16f404787d20034008804d0186004c04d83d7065603941d08a0d142205fc6238031061201b44bf8c59008e07fcbd887f50fe61fc43e288cb116a3f2c07086a8808f00440238e5921c9039604d804d03a2030c009832b07d2039419585252b32572444840e581f602a2070c32b0d5a1d74340868301c21c3a04dc04d07d20034008817318da0e9c0078c4b18d201b404d802f0aae000c8b9845f2351026e62583e9009a004463681d1074e1e1c4bf806d0e0e003c63483a70f0e286459b91370135030e02683e90022039404e810f18da0e9c0078a1918962cdc3c3897f18d244dc036809b91ea46a465a932b0186026c3ad93b111ee12a434c410f8022039404e804d07d2043c6238e3f0152034cbde813716f9043e00883d701ca027402683e900da043c1d08b332de62e0c08983bb022a0cc42c38c230a460e8403683ff109e215c4298851103e21cc3fb87c7119622d47e580ef01d6584435483eb034e1d7453384f718be47acab3828b03fe0d1c0f4892f045504561dd801107420fa460585232a820172089c011021e039404e804d07ae0e844bf8c592de650645c1410f809a01b400689a10a4a0eecacc889110a20484acd4105818a19d2072c04d006207441f480e501f20c6401980a9189603ee71f80d281f307540d48cfb04420edc2a480f7a79e02d2072c1d5002205cc198892501e6234a026c3e9001a00440b982b303420394026803303aa06a467d8221076e152405a86cb057203ce99780b7933e0322026c291002206d4159852502e60274abd8891111a224c463887d116e01745898271059e03cc8e386d90e9a02dc2a9804d02ed02de159856f016d03ce3ae8aaa809b0cc4154801102e61ac416f937f084617f40268ecf098a082479e807b11422792072c1a1056600440da829107d20034009832b01ca0684009832b056603c601990b081cb027428040b7816e00ba06bd7e7051d03469359040819b43b4b6a40cb87960072064c935051d03061cd835729b60e7a05ec38d06a102e68a48140816b0b9c15e801281670bbc00940959fea433c48240158086005422c40439d0a0bc4009403d8ade00440b993cd008500860fe92a91e65004e00880210f560254009803d128502560598095000209dc57a403d812a00842a985610aaa02e405a80210ac2025401e8013017a09cc6c382c0817b0084009825d113220e40e9855302e6004c3d593e10e9a344c1c3831927121c1c60c40b3812a008405985530ac2155406480b9840e1ca45f081d9161902d67df80208167095414780950166000413940b3807a4b640104095812a1eaa058c06903cd029630a86831969025601081cd007a158c93880950632008444c88392f822b640094095804214840e6803d0ac649c444988b71122231c346408b86322b6202ec6f1064a017203fc63b0e3647da02ec62314cd014629596cc807b00843d5878300a2004c144800103be0f3413b83c3018a19d43c88ad9066627240df805d11b2018c12d86410079018e04f841e807b0a240108173000640748f6803d023d0176010805100261eac00083cd1012486439640518f56008435587ab0a420972021c433177a24742b78d2902d60fb442640218086004c6c3802080870c5c17c804300421eac13b8b6f0d0e031439988bb11661f14927821a80870be40e48001161d008618b82f90116018c0b980950026073c01088bd1c2a08947d9402185f20c5c03180950026239c41988c70f120a3c028802111c62fa4b7d87ab17da188c715402185f20c5c045800302e601fc0318095002601441f380a500d61e246e783a9107a46f40108a27040a0ba48d94021862e000c02883e71b9e3dec0b982f900c60254009805d0746022c04b8043126a) (ReplayFast.packedGroup 6 0x5400e809d051e0084002832d1a260f9c006802900120a4c29184ae801308fc002809d065a344c41b87c502e652e40044029800a189c01481f72dbe0baa014c6d9000a02741968d131066231c1eb862702e601b44e590e503fe39640dd8ecf00522c6a010c005065a189c291964e802b0054007862707ce003401090b1005743940ef8149066a004c73780ff004f433c76d4021a526004c00a801d001e189c0108d9904ee009c1bf81050479009e280819f03a20b64343912504c2024c11d81ff302a0642010c3e7001e189c00e80152526004c00690e510ce05cc14981f704ee1e041b182cd05d63364c2b86d9050a1bc453788c2802b005418c83e7001a279200ac3e704420c64007800d0656004c010801508ae009a00ac3e7001a003c18c832b00260084110813f004e010ca2f82771ace0052013c31901ee010a010c67104ee131a00ec001001e189c1f3800d003a03c2007c00f0056008428883e700661c8c28a4021801e00843128026804300ac010800f0a220f9c28a8131005e00c411f83550a16334489187750dfa02e2018c51f219900be1f3800d21c900ae13b8021801e0a3c000802100560db41cc81c506a601b40e480c501de1ef43e1924f1126165c3aa8ad911b20ccc100836a8057147c5cf82b716c201b40e497bf30ae306a013c51f06d9008628f855316c200c4103400f87ce0034010828f004e1894015802f007a009c3128047196a07342c9875b0cfe1a1c385888d112609e443e87c300da003c7e5818307762e5405f849d123e108c45f8b9a808f009c31283e7001a0cbc15b806d039203bc3e0885108020ffc1d183bb08b100f68728027005e05cc2a9817b0ac62e7c15b96f30efe1d2c018c729257d00be1068aff2f7a2d82015c0210121009e0b9836d07320714062806d03a203bc3e188930b261e442a9874b0e520dbc2ab8559067e07641a9402180420db413b8005024e361c190965f003a0dac1a9858706c20f1a010c3e700560954006802700420c6413b8cbd000a0c846c38327003a18940b981ff005e388c15b8b61247201b461d90cd2fae017c6ad8833106e1d6c3f887c5104208ac9358008805f07fc002862507ce0034abd965f1122224c3f887c3116e02dc1da802f03d648e41b3402f80da0024115926b1bb1009e1f3802b001a09944778026805709dc00283b9039e0ada013c00d04ee099413482670c4a001406b87890712049c17a88bd187643944198837056e1a041af88510fe21f140368401045e002422f9358804318940108277000900863c48389024e190c41982b7194a1fc403690012291007618c8cfb000a0c9c009801906324cd40d780e501e603e200cc31903aa039401d92c706f5003e0369420801301b40754005802200140da8009039205fa004c011000a05fc008800518da0f5c0608623036a011c0b980090a224b840078c591e6622d445d88c710d653a41dd94092bb6388c37587650eda1c3c36c8746801f00440028c6d001200749704009800a00440608c6d0c4628340da804707ce002462f86ef001e121400c891720221ccc1f586810d062e0c01088cd10f21f1442a80b106ba31949a9804f0cba027c43080ed0946069c0154021802200140608c6d008e002462f80190e662e0c48b86830d024044377817507ae188c5088a0d02e60174715870d18160c6419586d90dbe1b6c00991f7055203a422681bb200a15f491084c500460824041843f087a029c79e83af1e11006637783d70c4606d445a88bb118e1f5442a805d1c561c34605831906561b64009983f01d2308c2a9815911c2319401e804f013e15442668860801f1bbc1eb8623142228340da8c590062031c0108f33003201ac034802f116a22ec43b88c70f8a21ac252870d01da53a436c86df0db602641df87a501d21f7c2b7842718c90026002801118da06d406080470a56002445a88bb118e21ac02e8c0b2d9a502474d8c588013011c002801118da030479980cb18b100160608787008e00140078a19143a06841dc8c690aaa4c3c44693b510ca21f45c280090c3a185c013812f009a318c47084a10a26309c0d183bb00a2317406e874f12ee108c8ef8b3680a312842aa930f11261f0c05888b7111a21f4432878724f250bc11486ed2e0a01ac040807f06ba14e40ae8d62809b0684295805128123a6c62e40278182011c00283b90f0e06840078c690aaa4c3c9da8b850012185c30e8893116e2234432889110ee287450c8c0f06e2009c63181310a56007462e868529d21bb41dd850d2e0a01fc06d401d8196011a004c1a1001e31a42aa930f112622dc446887d112221dca6e83eb18ba03740048c0f003a318c013c513024500769d6805905f6127c15a4009801e31a4097805118c623841ae8c2712ee2cda002c0c1008e188c002852100aa0a1c4488893118e22dc39982cf001205dc222852100ba09c431187870eba1a1438a82bf0656014400981bd0b0e0132004c0050182148402a8287112622dc39982cf1122231c02e8271111e1f44446881f0fe20074185830f0c46011c1f3801102e6240ca8a809d04b20b7c0138013066259e4b3183eb014a1d74340865d22861b6436d81bb232a1f849c492210f5e200414581ff041207a409491b9001201bc11540558ac6155412c890302ed0076060802f003a0afc34285210c46))) (q (ReplayFast.packedGroup 6 0x1f2003cf7b0007015c01480070026000c005801700c1000e08180070026094c03880090056000c6e0889501463942005c0230025001e0038ced0016010400c4017800e02d400b8021005701040114017889a005c1f380210576373c0818e5100060cc44fa4023800e0bba010c013000e00ac0108012802f008c22682bb0012005a015c0412b2100a600380b48047004c0068021800e3b74112800a8033089476e400b800e000c6f982dd058a3682003c1030016001c02480128017002c18c8007006e008c071807c801709bc003c0210016001c13b94cb00320086003800300160b9401090830222372ca8a94828043000c00582ff2025002e00189e4800f001c147824f0016004c0018021006e433c24c8ef309c220ea010c007051e093c00580198062004a005c007066a0a3a003c0070006010c14786d92562077c52680d4800f000c11a828e8007037c005801903de0654003828f000624d465f4019800e00640028327003700840094019800e0a3c00580050206000c03383e7007601d43c58223064e037c00d8255007a0f62005c3690006094c00c80090576001c147800302061d040a4836904ca00a417780371f2a00bc8339107294a002c721802b0fd6291c4b7972a8053006408182e505190066003828f02860064014807700e60cdca6583030072099c491833c8073000c1c0802980262764003801904420a3c001836923d2276c9fb40198026276401b8007051e0da400189350595001e03381df00520aec00c8ad902920ccc10a8009015200e407f80071cdd00e656c810305190066014801900ce1f6403a40198076077c0148333071a00e400c833300520aec081828d006e3b7487287db240e0b7404340198206077c0148333071a00e4039803b00ee04b4001861304321f6c129805105ba0b147648019097a0914763403985762feca2a92a504d61da401c403d84ca44c40688e78805f373c00d82191c5a135c3f2401b9b9e38dc26b8e988033290476e400b85563fea001c02f006e0064033801b00ea00ec0228073027a002c042800106ee0a3c13580cd0005002e00d83e7089a002c00bcdcf0005002e05d801b0032019c03a89ed004a050c01780370076025c15d8047000a0a3c01e826b0016042c4de8749002e4acc04e83dd106e1f14075829a808f006c13b801900ce01d41999455007b00bc01b8031ad860b7483b402f93b200bc226801b0032019c03a89ed004a050c01d83e70026373c177800b0222037c0188e7f08ea0492018c477294900be00d801900ce01d44f6802501fa04f40398369008a0214032817500020ddc2ea828f13b209ac52390768057403c8984017802e11bc783401b80ce006c00480a9005e0ccc01580078c460a0460b800104ee0fbc02d800680570034015402f95b2006ea638053133e006414783790eea1d9c34e869f001a0024230899f012e55140a480a9001a00140338abd0f620dccb6a40198446006c00c90e505a2004c0458021851e002409b40198036088c18c8021000a00641968d870642093404290e5016a02b40128169054e1b3c601402180420004042402183be00ec18c8045015a0c440a7401b863200dc56c800505e2361a005c4690539001e005801b000e00445cf401b801609e2003c00b051e4a4c009800700022bfa003c00b07321e1c0038565013e046c0c6400b851e002c01886230042001c2c7800902e60a3c1578001008d002e147800b002200f2005c011051e006c0338007006200bc11a81750c4611340b98b750de2012c009804f06c62decbe48cd90db200dc00580831109013e3c88173089a439401b8e4480974a4c147402f805e0a3a018c01b051e070c03680a90062500c1c14031800e070c147800106fe006c033878303a215940318597034e224440b823506fa1bc4192819d0135006e1478011000e006c0e183830f06030c000837e8037004431187810036001c0b9828f000200c41668afb1f961f043de87c525262b64463881f1176004c18c83330d5a0fac5ba875d0da21c3c4e38b7a80630a3c00080070062011e16c81cd1e5215943ae868505862b6418c953b03c608b413d4031851e00860e880308037001c1478009000202a41578b8b23062bda00bc475082d001e081828f011a0cd400987bf051e023419a80130002012c00886d900361444023811b0292077c1c683331392013c004818b28e2007cb0390312f92005c1ca8dc1104e12140038da51d59006e147808d00960ccc19a818b00420154a38951b26465f242f8824d003611f202ac103051e00040ef808d071a0ccc02589c9066a4ecc0278013031639bc4de805100aa529473d805d802626f4267858b1d463ad447e821f0036367c277813d1301015626b82c705ba3d6a028c3131de5012e147808d066a004c199804b009b01349039590809b2eac86781008097013c147808d066a004c004838d031600840a4804d1b9a5644013824f0096100c1d581dc809b0234147833506660132025c04b171d013e147808d066a0ccc0818037009b004cac892070129011e1bf82d915f623e457f403d80022bea010c28f05ae024409d81c900422e445ca83490c460b5c018c52101a600be1958029a526004a010c28f0f2e00249898b86803b5bdc647401584da32e2007c2651b5d0026008800f002a00141968a89001e) (q (ReplayFast.packedGroup 5 0x400b8019051e007400f824d002a004c239928d00f601e405a86cb00e601dc5fd81f5082e4b2430794f7014e46bc79e401f800602d41c08241004a04442c5401d884200660018f7b000233ec00b81070032101c03c80b50be21b2c0168003051e24d43bb8b150366087436140198002054200bc00300023db200ac32700090006004801d0002001c00b801d266a052400c82bb0632276405b8387066e0054a458514803b000c00b80070286052400c82bb003a0ccc00f80ff1cde09dca2a94631e9e033c9d9805c803b004400b828f000e050c0a4801905760c6419b801513b202dc00e86cb006a45fc28a401d85760cdc0088283291602bc00e401780320aec00b87bf005e404a00fc2bb01ea0c14ac8401d800614547be4017802e00cc003801906324cd415d8005051e310c28883f121ca0d7ca0987071856098c55840178032040c1d68011000e006418c80170a22000c04e80a9057600141f88eb721ca0b8457587b4802f001c00c928705760a3c9fb80af007d005600183f11f81001e00380150076005c4ba400780060054016801500320aec003801d04a6007c9d98923004a0ccc1c6803b04ee0e5c1c8872b13d60b2405084410222016465c401f8006005400e803b01b100760038253002a248c23d8019057600ec09e8025003a17c40af93b32a361cbc1cb4007802a005c00a813d02860a3c07380250032094c133823f021239bc0028029000d005600c801513b20e1c3df4015802a008400c8511063214ac296801d0db2027400283dd106e001c90c836504ba07dc5b0964116b500764ec8018802b0e2c010801905760054199801d00461b2c00f82028047000c801802702ca058c10f82e11d450086010838b002a006415d937b0666008c818801c8047006415d804c8043001400a801905760c6419b81e526f64a1c04e83dd106e4864003802106be0d940cb83db2bd2396419d85831645007600190031cde18c4163801c80430a3c11f835b0ede035a00ac0190576008c010802b005e56441c681470e720ccc4e4852b002900ae15d80ab066e0bfc18381532b21008e00c82bb0042008c01795910a5600aa017c24f04d609b405e402b86660e2c1e78769163e0bdc3798d690b09008e001802100320aec19b82ff051e09ac2958147020656440c492e2804309f401080190576532c15d959100461082014c35f06ca0fda011c2330e2e2272010c27d01910066009800b02920cd400c401d9b3e087c751401980060064004800b0a220c6400e933507e23ec200ec0a9000a004404e812707e200741ee4019a026004c19887ad0206106a00bc0030059002e0818003011e) (ReplayFast.packedGroup 3 0x22001c00680050002002c2888ad9002a0fc4001400580022b6400380090002010c01b8011000a006c0018ee500260fcc1f88511231633ec0c083ee80030da4000800d000f003c06f8006801f003c00382370085003e007800700822762007c00f000e01040818016801f001c0208088800f001c56c800e800f1e2c0034017821a02ca007c78b001d000e0018f728027000c7b4400f8006040c1478001003200ec00b8015002626ac95880b500860b549fb88e9001e0de40fa815325c5003e00c803b00020a3c0078380803300640008017051e00540098107003a01e400f824d1cee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39143 : (runProg 6 (evenMask 217) (s39143,get4 s39143 0) p39143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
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
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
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
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h42 h74 h76 h82 h84 h86 h88 h94 h104 h106 h124 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39143 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R Z7349 u94 94),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),Z4522,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1844 u40 40),Z5594,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2622 113),Z6842,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3737,Z7623,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4757,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z1975,Z5775,Z1975,Z1975⟩,⟨(R u63 Z2808 63),Z7012,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3996,Z7736,(R u1 Z414 1)⟩,⟨Z1370,Z5102,Z1370,Z1370⟩,⟨Z2225,(R Z6186 u82 82),Z2225,Z2225⟩,⟨(R u127 Z3063 127),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4356,Z7841,Z690⟩,⟨(R Z1627 u24 24),Z5459,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6643 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,Z7383,(R u65 Z27 65)⟩,⟨(R u20 Z984 20),Z4556,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1870 u104 104),Z5654,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2664,Z6874,Z2664,Z2664⟩⟩,⟨⟨(R Z268 u22 22),Z3773,Z7650,(R Z268 u22 22)⟩,⟨Z1260,(R Z4811 u124 124),Z1260,Z1260⟩,⟨(R u42 Z2084 42),(R Z5814 u124 124),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2855,Z7036,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z524 15),Z4032,Z7758,(R u15 Z524 15)⟩,⟨(R u20 Z1399 20),Z5129,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u42 Z2254 42),(R (R Z6267 u40 40) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3139 63),(R (R (R Z7157 u40 40) u74 74) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4400,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2502 u104 104),(R Z6735 u74 74),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3321,(R Z7262 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7450,(R u1 Z44 1)⟩,⟨(R u86 Z1052 86),Z4610,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1917,Z5709,Z1917,Z1917⟩,⟨(R u49 Z2713 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3854,Z7681,(R u15 Z302 15)⟩,⟨Z1291,Z4845,Z1291,Z1291⟩,⟨(R u42 Z2140 42),Z5998,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u49 Z2921 49),(R Z7058 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z601 76),Z4148,(R (R Z7781 u40 40) u104 104),(R u76 Z601 76)⟩,⟨Z1456,Z5153,Z1456,Z1456⟩,⟨Z2328,(R (R Z6467 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u126 Z3217 126),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z752 79),Z4446,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1786,Z5533,Z1786,Z1786⟩,⟨(R u113 Z2533 113),(R Z6762 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,(R Z7284 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R (R Z7590 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),Z4684,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1944,Z5740,Z1944,Z1944⟩,⟨(R Z2776 u22 22),Z6978,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z353,Z3885,(R (R (R Z7713 u40 40) u94 94) u104 104),Z353⟩,⟨Z1307,Z4871,Z1307,Z1307⟩,⟨(R u42 Z2156 42),(R (R Z6076 u40 40) u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u42 Z2981 42),(R Z7106 u74 74),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4184 u124 124),(R (R Z7821 u40 40) u104 104),(R u79 Z645 79)⟩,⟨Z1503,(R Z5188 u124 124),Z1503,Z1503⟩,⟨(R u42 Z2359 42),(R (R Z6575 u40 40) u104 104),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3247 63),(R Z7222 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4484,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1814,Z5554,Z1814,Z1814⟩,⟨(R u49 Z2549 49),Z6813,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,(R Z7321 u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R (R Z7355 u40 40) u104 104),(R u1 Z8 1)⟩,⟨Z961,Z4534,Z961,Z961⟩,⟨Z1852,Z5603,Z1852,Z1852⟩,⟨(R u113 Z2633 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3746,Z7631,(R u65 Z226 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4763,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2001 u40 40),Z5780,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2821 63),(R (R Z7017 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4004,Z7746,(R u65 Z446 65)⟩,⟨Z1377,Z5107,Z1377,Z1377⟩,⟨Z2237,(R Z6202 u82 82),Z2237,Z2237⟩,⟨Z3087,(R Z7134 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z695,(R Z4364 u124 124),Z7852,Z695⟩,⟨(R Z1631 u24 24),Z5468,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6650 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7249 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,Z7390,(R u65 Z31 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4574,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1892,Z5663,Z1892,Z1892⟩,⟨Z2679,Z6882,Z2679,Z2679⟩⟩,⟨⟨Z277,Z3813,Z7663,Z277⟩,⟨Z1265,Z4820,Z1265,Z1265⟩,⟨(R u42 Z2090 42),(R Z5855 u124 124),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7042 u74 74) u82 82) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z531 15),Z4040,Z7762,(R u15 Z531 15)⟩,⟨Z1407,(R Z5136 u124 124),Z1407,Z1407⟩,⟨(R u76 Z2275 76),(R (R Z6322 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7162 u74 74),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4407,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1735,Z5512,Z1735,Z1735⟩,⟨(R u49 Z2510 49),(R Z6742 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R Z7270 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R (R Z7470 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u86 Z1059 86),Z4628,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1922,Z5714,Z1922,Z1922⟩,⟨(R u113 Z2732 113),(R Z6912 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3861,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u15 Z317 15)⟩,⟨Z1295,Z4851,Z1295,Z1295⟩,⟨(R u42 Z2144 42),Z6014,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2946 113),(R Z7063 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z611 76),Z4156,(R (R Z7799 u40 40) u104 104),(R u76 Z611 76)⟩,⟨Z1471,Z5159,Z1471,Z1471⟩,⟨Z2342,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2342,Z2342⟩,⟨(R u126 (R Z3226 u94 94) 126),(R Z7186 u82 82),(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u15 Z760 15),Z4454,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z5538,Z1791,Z1791⟩,⟨(R u113 Z2537 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,(R Z7288 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3684,Z7602,(R u20 Z147 20)⟩,⟨(R u88 Z1159 88),Z4698,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1956,(R Z5745 u124 124),Z1956,Z1956⟩,⟨(R u126 Z2781 126),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R Z375 u40 40),Z3931,(R (R (R Z7717 u40 40) u94 94) u104 104),(R Z375 u40 40)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4894,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u42 Z2162 42),Z6096,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7113 u74 74),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4320,(R (R Z7825 u40 40) u104 104),(R u79 Z656 79)⟩,⟨(R (R Z1525 u22 22) u62 62),Z5421,(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩,⟨(R Z2372 u62 62),Z6618,(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨(R u127 Z3251 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z811,Z4496,Z811,Z811⟩,⟨Z1820,Z5562,Z1820,Z1820⟩,⟨(R u113 Z2569 113),(R Z6818 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,Z7328,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,Z7361,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z4539,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1859,Z5608,Z1859,Z1859⟩,⟨Z2645,(R (R Z6865 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R Z7641 u94 94),(R u65 Z237 65)⟩,⟨Z1242,Z4802,Z1242,Z1242⟩,⟨Z2019,(R Z5786 u124 124),Z2019,Z2019⟩,⟨(R u127 Z2837 127),(R (R Z7021 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4008,(R (R Z7750 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1389,Z5112,Z1389,Z1389⟩,⟨Z2242,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2242,Z2242⟩,⟨Z3094,(R Z7143 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R Z719 u74 74),Z4376,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1659,Z5477,Z1659,Z1659⟩,⟨(R Z2475 u40 40),Z6702,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7253 u82 82),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7412 u94 94),(R u1 Z36 1)⟩,⟨Z1023,(R Z4584 u124 124),Z1023,Z1023⟩,⟨Z1897,Z5672,Z1897,Z1897⟩,⟨(R Z2696 u84 84),(R Z6891 u74 74),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u86 Z287 86),Z3823,(R (R Z7670 u40 40) u104 104),(R u86 Z287 86)⟩,⟨Z1282,(R Z4824 u124 124),Z1282,Z1282⟩,⟨(R Z2130 u106 106),(R Z5869 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2886,(R (R Z7047 u74 74) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4132,Z7766,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1423 76),Z5143,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2295,Z6338,Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z7167 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4414 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1759 u106 106),(R Z5519 u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2525 113),(R Z6751 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R Z7567 u94 94),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4636,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1930,Z5720,Z1930,Z1930⟩,⟨(R u113 Z2743 113),Z6922,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3866,(R Z7695 u94 94),(R u79 Z334 79)⟩,⟨Z1299,Z4856,Z1299,Z1299⟩,⟨(R u42 Z2148 42),(R Z6030 u74 74),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u113 Z2955 113),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4168,Z7804,(R u76 (R Z615 u74 74) 76)⟩,⟨Z1492,(R Z5163 u124 124),Z1492,Z1492⟩,⟨Z2347,(R (R Z6542 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4462 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1799,Z5543,Z1799,Z1799⟩,⟨Z2541,Z6777,Z2541,Z2541⟩,⟨Z3452,(R Z7292 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3710,Z7609,(R u76 Z172 76)⟩,⟨Z1167,Z4712,Z1167,Z1167⟩,⟨Z1960,Z5753,Z1960,Z1960⟩,⟨Z2791,(R Z6991 u94 94),Z2791,Z2791⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3954,(R Z7723 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z4899 u124 124),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2210,(R Z6130 u74 74),Z2210,Z2210⟩,⟨(R u63 Z3025 63),(R (R Z7118 u74 74) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4328,(R (R Z7829 u40 40) u104 104),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5428,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2383,(R (R Z6631 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u127 Z3255 127),(R Z7233 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4504,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1827,(R Z5575 u124 124),Z1827,Z1827⟩,⟨(R u113 Z2575 113),Z6828,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,Z7333,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R (R Z7379 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u20 Z974 20),(R Z4545 u124 124),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1866 u104 104),(R Z5623 u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u20 Z2656 20),Z6869,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z249,Z3764,Z7646,Z249⟩,⟨Z1254,Z4807,Z1254,Z1254⟩,⟨(R Z2027 u104 104),(R Z5805 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),Z7028,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u42 Z477 42),Z4018,Z7754,(R u42 Z477 42)⟩,⟨Z1394,Z5118,Z1394,Z1394⟩,⟨Z2247,(R Z6226 u82 82),Z2247,Z2247⟩,⟨Z3124,(R (R (R Z7153 u40 40) u74 74) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4386,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2479 u40 40),Z6715,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3317,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R Z7441 u94 94),(R u1 Z40 1)⟩,⟨(R Z1045 u22 22),Z4602,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1906,(R Z5678 u124 124),Z1906,Z1906⟩,⟨Z2700,(R Z6899 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z292 86),Z3830,Z7674,(R u86 Z292 86)⟩,⟨Z1287,(R Z4836 u124 124),Z1287,Z1287⟩,⟨Z2135,Z5978,Z2135,Z2135⟩,⟨(R u88 Z2903 88),(R (R Z7051 u74 74) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z556 79),Z4140,(R (R Z7776 u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1447,Z5148,Z1447,Z1447⟩,⟨Z2318,(R (R Z6422 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u126 Z3209 126),(R Z7173 u82 82),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z748 79),Z4428,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u106 106),Z5528,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2529 113),(R Z6758 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z7279 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u65 Z118 65)⟩,⟨Z1142,(R Z4644 u124 124),Z1142,Z1142⟩,⟨Z1934,Z5728,Z1934,Z1934⟩,⟨Z2753,Z6961,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R Z7708 u94 94),(R u79 Z343 79)⟩,⟨Z1303,Z4863,Z1303,Z1303⟩,⟨(R u42 Z2152 42),Z6062,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2965,(R Z7101 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z621 15),Z4176,Z7817,(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),Z5178,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2352,Z6558,Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4476,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1810,Z5548,Z1810,Z1810⟩,⟨(R u49 Z2545 49),Z6790,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R (R Z7300 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3722,(R (R Z7615 u40 40) u104 104),(R u76 Z185 76)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4753,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z1971 u104 104),Z5758,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u86 Z2795 86),Z6998,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u88 Z393 88),Z3980,(R Z7729 u94 94),(R u88 Z393 88)⟩,⟨Z1363,Z5093,Z1363,Z1363⟩,⟨Z2217,(R (R (R Z6144 u40 40) u74 74) u104 104),Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R (R Z7124 u74 74) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z683,Z4348,Z7833,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5443,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u126 Z2390 126),(R (R Z6638 u40 40) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3260 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u20 Z878 20),Z4517,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1834,(R Z5582 u124 124),Z1834,Z1834⟩,⟨(R u49 Z2598 49),(R Z6836 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,Z7342,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R Z7350 u94 94),(R u1 Z5 1)⟩,⟨Z934,Z4524,Z934,Z934⟩,⟨Z1846,(R Z5596 u124 124),Z1846,Z1846⟩,⟨(R u113 Z2623 113),Z6843,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3738,Z7626,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4758,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z1976 u104 104),Z5776,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2811 63),Z7014,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3998,(R (R Z7741 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1371,Z5104,Z1371,Z1371⟩,⟨Z2229,(R (R Z6190 u82 82) u94 94),Z2229,Z2229⟩,⟨(R Z3068 u124 124),(R Z7131 u74 74),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z691,Z4358,Z7845,Z691⟩,⟨(R Z1628 u24 24),Z5460,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6646 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7246 u82 82) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z7387,(R u65 Z28 65)⟩,⟨(R u20 Z985 20),Z4560,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1871,Z5659,Z1871,Z1871⟩,⟨(R u20 Z2665 20),Z6875,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R Z270 u22 22),Z3774,Z7651,(R Z270 u22 22)⟩,⟨Z1261,Z4815,Z1261,Z1261⟩,⟨(R u42 Z2086 42),Z5828,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2859,(R (R Z7037 u74 74) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z525 15),Z4034,Z7759,(R u15 Z525 15)⟩,⟨Z1401,Z5132,Z1401,Z1401⟩,⟨(R u42 Z2256 42),Z6310,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u63 Z3140 63),(R Z7158 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4404,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z5509,Z1712,Z1712⟩,⟨Z2503,(R Z6738 u74 74),Z2503,Z2503⟩,⟨Z3324,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,Z7451,(R u1 Z45 1)⟩,⟨(R u86 Z1053 86),Z4612,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1918,Z5711,Z1918,Z1918⟩,⟨(R u49 Z2717 49),(R Z6907 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3858,Z7682,(R u15 Z305 15)⟩,⟨Z1292,(R Z4847 u124 124),Z1292,Z1292⟩,⟨(R u42 Z2141 42),(R (R Z6002 u40 40) u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u49 Z2932 49),(R Z7060 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z608 76),Z4150,Z7783,(R u76 Z608 76)⟩,⟨Z1464,Z5154,Z1464,Z1464⟩,⟨Z2329,Z6470,Z2329,Z2329⟩,⟨(R u126 Z3220 126),(R Z7182 u82 82),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u79 Z754 79),Z4448,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,Z5534,Z1787,Z1787⟩,⟨(R u113 Z2534 113),(R Z6763 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z7285 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,Z7595,(R u65 Z130 65)⟩,⟨Z1155,(R Z4688 u124 124),Z1155,Z1155⟩,⟨(R Z1946 u40 40),(R Z5741 u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2777 u22 22) u62 62),Z6979,(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩⟩,⟨⟨Z354,Z3886,(R (R (R Z7714 u40 40) u94 94) u104 104),Z354⟩,⟨Z1308,Z4889,Z1308,Z1308⟩,⟨(R u42 Z2157 42),Z6086,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z2987 u62 62),(R Z7108 u74 74),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u79 Z646 79),Z4314,(R (R Z7822 u40 40) u104 104),(R u79 Z646 79)⟩,⟨Z1506,(R Z5190 u124 124),Z1506,Z1506⟩,⟨(R u42 Z2361 42),Z6590,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3248 127),(R Z7223 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4490,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1815,Z5555,Z1815,Z1815⟩,⟨(R u49 Z2550 49),Z6814,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,Z7322,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,Z7356,(R u1 Z9 1)⟩,⟨(R Z964 u84 84),Z4536,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,Z5604,Z1853,Z1853⟩,⟨(R u113 Z2634 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u65 Z227 65)⟩,⟨Z1235,Z4764,Z1235,Z1235⟩,⟨(R Z2002 u40 40),(R Z5781 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2824 63),(R (R Z7018 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4005,Z7747,(R u65 Z447 65)⟩,⟨Z1381,Z5109,Z1381,Z1381⟩,⟨Z2238,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2238,Z2238⟩,⟨Z3091,(R Z7135 u74 74),Z3091,Z3091⟩⟩,⟨⟨Z706,Z4370,Z706,Z706⟩,⟨(R u88 Z1649 88),Z5469,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6651 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3604,Z7392,(R u65 Z32 65)⟩,⟨(R (R u20 Z993 20) u24 24),Z4576,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1893,Z5668,Z1893,Z1893⟩,⟨Z2685,(R (R Z6884 u74 74) u82 82),Z2685,Z2685⟩⟩,⟨⟨(R u86 Z281 86),Z3814,(R (R Z7667 u40 40) u104 104),(R u86 Z281 86)⟩,⟨Z1267,Z4821,Z1267,Z1267⟩,⟨Z2122,(R Z5858 u124 124),Z2122,Z2122⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7043 u74 74) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4042 u124 124),Z7763,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u20 Z1409 20),Z5138,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u76 Z2277 76),(R (R Z6323 u40 40) u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7163 u74 74),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4408,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1750,Z5515,Z1750,Z1750⟩,⟨(R u49 Z2511 49),(R Z6743 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3335,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3645,(R (R Z7471 u40 40) u104 104),(R (R Z87 u74 74) u82 82)⟩,⟨Z1075,Z4630,Z1075,Z1075⟩,⟨Z1923,(R Z5715 u124 124),Z1923,Z1923⟩,⟨(R u113 Z2733 113),(R Z6914 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3862,(R Z7692 u94 94),(R u15 Z320 15)⟩,⟨Z1296,Z4853,Z1296,Z1296⟩,⟨(R u42 Z2145 42),Z6018,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u113 Z2947 113),(R Z7066 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4158,(R (R Z7800 u40 40) u104 104),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1473,Z5160,Z1473,Z1473⟩,⟨Z2343,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2343,Z2343⟩,⟨(R u126 (R Z3227 u94 94) 126),(R Z7187 u82 82),(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨(R u15 Z761 15),Z4456,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1796,Z5539,Z1796,Z1796⟩,⟨(R u113 Z2538 113),Z6774,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z7289 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3686,(R (R Z7605 u40 40) u104 104),(R u20 Z153 20)⟩,⟨(R u88 Z1161 88),Z4700,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1957,Z5747,Z1957,Z1957⟩,⟨Z2782,(R Z6986 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3938,(R Z7718 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1337 u74 74) u94 94),Z4895,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2189,(R (R Z6102 u74 74) u82 82),Z2189,Z2189⟩,⟨Z3018,(R Z7114 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),Z4322,(R (R Z7826 u40 40) u104 104),(R u79 Z657 79)⟩,⟨(R (R Z1526 u22 22) u62 62),Z5422,(R (R Z1526 u22 22) u62 62),(R (R Z1526 u22 22) u62 62)⟩,⟨Z2376,Z6622,Z2376,Z2376⟩,⟨(R u127 Z3252 127),(R Z7228 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4498,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1821,(R Z5564 u124 124),Z1821,Z1821⟩,⟨(R u113 Z2570 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,Z7329,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R (R Z7370 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z969,Z4540,Z969,Z969⟩,⟨Z1860,Z5613,Z1860,Z1860⟩,⟨Z2647,(R (R Z6866 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z238 65),Z3761,(R Z7642 u94 94),(R u65 Z238 65)⟩,⟨Z1247,Z4803,Z1247,Z1247⟩,⟨Z2022,Z5792,Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z7023,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4012,(R (R Z7751 u40 40) u104 104),(R Z455 u74 74)⟩,⟨Z1390,(R Z5113 u124 124),Z1390,Z1390⟩,⟨(R u42 Z2243 42),(R Z6210 u82 82),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3095,(R (R (R Z7145 u40 40) u74 74) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4378,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5478,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2476 u40 40),Z6710,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3298 127),(R Z7254 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R (R Z7427 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z1037,Z4592,Z1037,Z1037⟩,⟨Z1899,Z5674,Z1899,Z1899⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6893 u74 74),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨Z288,Z3826,(R (R Z7671 u40 40) u104 104),Z288⟩,⟨Z1283,Z4827,Z1283,Z1283⟩,⟨(R Z2131 u106 106),(R Z5958 u74 74),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u88 Z2889 88),(R (R Z7048 u74 74) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z550 79),Z4134,Z7767,(R u79 Z550 79)⟩,⟨(R u76 Z1426 76),Z5144,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2300,Z6342,Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R Z7169 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4416 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1760 u106 106),Z5521,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2526 113),(R Z6752 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R (R Z7571 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4638,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1931,Z5721,Z1931,Z1931⟩,⟨(R u113 Z2744 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3868,(R Z7696 u94 94),(R u79 Z335 79)⟩,⟨Z1300,(R Z4857 u124 124),Z1300,Z1300⟩,⟨(R u42 Z2149 42),(R Z6034 u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u113 Z2956 113),(R Z7097 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z616 76),Z4170,Z7806,(R u76 Z616 76)⟩,⟨Z1493,Z5166,Z1493,Z1493⟩,⟨Z2348,(R (R Z6543 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z7197 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4470,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1800,Z5545,Z1800,Z1800⟩,⟨(R u49 Z2542 49),Z6778,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,Z7294,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3716,(R (R Z7612 u40 40) u104 104),(R u76 Z176 76)⟩,⟨Z1168,(R Z4714 u124 124),Z1168,Z1168⟩,⟨Z1967,Z5755,Z1967,Z1967⟩,⟨(R u86 Z2792 86),Z6993,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u88 Z382 88),Z3958,(R Z7724 u94 94),(R u88 Z382 88)⟩,⟨Z1341,(R Z4901 u124 124),Z1341,Z1341⟩,⟨Z2211,(R Z6138 u74 74),Z2211,Z2211⟩,⟨(R u63 Z3031 63),(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z669,Z4334,(R (R Z7830 u40 40) u104 104),Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5429 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u126 Z2384 126),(R (R Z6632 u40 40) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3256 127),(R Z7235 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4506 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨(R Z2593 u82 82),(R (R (R Z6832 u40 40) u94 94) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3512,(R (R Z7336 u40 40) u104 104),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R (R Z7380 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z978 20),(R Z4546 u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1867 u104 104),(R Z5648 u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2658,Z6870,Z2658,Z2658⟩⟩,⟨⟨Z258,Z3765,Z7647,Z258⟩,⟨Z1256,Z4808,Z1256,Z1256⟩,⟨(R Z2028 u104 104),Z5807,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),Z7031,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4020,Z7755,(R u42 Z478 42)⟩,⟨Z1395,Z5123,Z1395,Z1395⟩,⟨Z2248,(R Z6230 u82 82),Z2248,Z2248⟩,⟨(R u63 Z3136 63),(R (R (R Z7154 u40 40) u74 74) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4388,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5501 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2492,(R (R Z6724 u40 40) u104 104),Z2492,Z2492⟩,⟨Z3318,(R Z7259 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z7442 u94 94),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),Z4604,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1907,(R Z5703 u124 124),Z1907,Z1907⟩,⟨(R u49 Z2705 49),(R Z6900 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3831,Z7675,(R u86 Z293 86)⟩,⟨Z1288,Z4838,Z1288,Z1288⟩,⟨(R u42 Z2137 42),(R Z5986 u94 94),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z2906 u104 104),(R (R Z7052 u74 74) u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z557 79),Z4142,(R (R Z7777 u40 40) u104 104),(R u79 Z557 79)⟩,⟨Z1452,Z5149,Z1452,Z1452⟩,⟨Z2319,Z6438,Z2319,Z2319⟩,⟨(R u126 Z3211 126),(R Z7175 u82 82),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z749 79),Z4434,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,Z5529,Z1765,Z1765⟩,⟨(R u113 Z2530 113),(R Z6759 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z7280 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R Z7584 u94 94),(R u65 Z126 65)⟩,⟨(R Z1150 u24 24),Z4676,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1941,Z5729,Z1941,Z1941⟩,⟨Z2756,Z6963,Z2756,Z2756⟩⟩,⟨⟨(R u79 Z344 79),Z3882,(R Z7710 u94 94),(R u79 Z344 79)⟩,⟨Z1304,Z4864,Z1304,Z1304⟩,⟨(R u42 Z2153 42),Z6064,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u42 Z2968 42),(R Z7102 u74 74),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u15 Z622 15),Z4178,(R (R Z7818 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),Z5179,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u42 Z2353 42),Z6562,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3238 63),(R Z7217 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4478,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1811,(R Z5549 u124 124),Z1811,Z1811⟩,⟨(R u49 Z2546 49),Z6809,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,Z7304,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3724,(R (R Z7617 u40 40) u104 104),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4754,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z1972 u104 104),(R Z5759 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u86 Z2797 86) 126),Z6999,(R u126 (R u86 Z2797 86) 126),(R u126 (R u86 Z2797 86) 126)⟩⟩,⟨⟨(R Z401 u104 104),Z3990,(R Z7731 u94 94),(R Z401 u104 104)⟩,⟨Z1364,Z5098,Z1364,Z1364⟩,⟨Z2218,(R Z6162 u74 74),Z2218,Z2218⟩,⟨(R u127 Z3057 127),(R (R Z7125 u74 74) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z687,Z4350,Z7836,Z687⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5450,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u126 Z2394 126),(R (R Z6639 u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 Z3261 127),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u20 Z879 20),Z4518,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1838,(R Z5584 u124 124),Z1838,Z1838⟩,⟨(R u49 Z2610 49),(R Z6838 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R Z7343 u94 94),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3539,(R Z7351 u94 94),(R u1 Z6 1)⟩,⟨Z935,Z4530,Z935,Z935⟩,⟨Z1847,Z5598,Z1847,Z1847⟩,⟨(R u113 Z2624 113),Z6845,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z7627,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4759,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z1977,(R Z5777 u124 124),Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z7015,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4000,Z7742,(R u1 Z420 1)⟩,⟨Z1375,Z5105,Z1375,Z1375⟩,⟨Z2235,(R Z6194 u82 82),Z2235,Z2235⟩,⟨Z3085,(R Z7132 u74 74),Z3085,Z3085⟩⟩,⟨⟨Z693,Z4360,Z7846,Z693⟩,⟨Z1629,(R Z5462 u124 124),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6647 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3598,Z7388,(R u65 Z29 65)⟩,⟨(R u20 Z986 20),Z4568,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1873,Z5660,Z1873,Z1873⟩,⟨(R u20 Z2666 20),Z6878,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R Z272 u22 22),Z3792,(R (R Z7653 u40 40) u104 104),(R Z272 u22 22)⟩,⟨Z1262,Z4816,Z1262,Z1262⟩,⟨(R u42 Z2087 42),(R Z5833 u124 124),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z2860,(R (R Z7038 u74 74) u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z529 15),Z4036,Z7760,(R u15 Z529 15)⟩,⟨(R u20 Z1403 20),Z5134,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2259,Z6312,Z2259,Z2259⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7159 u74 74),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4405,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u42 Z1723 42),Z5510,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2504 u104 104),(R Z6740 u74 74),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3325,(R Z7267 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R (R Z7468 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u86 Z1057 86),(R Z4614 u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1919,Z5712,Z1919,Z1919⟩,⟨(R u49 Z2719 49),(R Z6909 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3859,Z7685,(R u15 Z308 15)⟩,⟨Z1293,Z4849,Z1293,Z1293⟩,⟨(R u42 Z2142 42),(R (R Z6003 u40 40) u104 104),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2940 113),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z609 76),Z4152,(R (R Z7797 u40 40) u104 104),(R u76 Z609 76)⟩,⟨Z1465,(R Z5155 u124 124),Z1465,Z1465⟩,⟨Z2330,Z6482,Z2330,Z2330⟩,⟨(R u126 Z3224 126),(R Z7183 u82 82),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u79 Z757 79),Z4450,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1788,Z5536,Z1788,Z1788⟩,⟨(R u113 Z2535 113),Z6767,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R Z7286 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z7596,Z139⟩,⟨(R u88 Z1156 88),Z4694,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1948 u40 40),Z5743,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2778 u22 22) u62 62),(R Z6982 u94 94),(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩⟩,⟨⟨Z364,Z3914,(R (R (R Z7715 u40 40) u94 94) u104 104),Z364⟩,⟨Z1318,Z4890,Z1318,Z1318⟩,⟨(R u42 Z2158 42),Z6090,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u126 Z2998 126),(R (R (R Z7111 u40 40) u74 74) u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4316,(R (R Z7823 u40 40) u104 104),(R u79 Z647 79)⟩,⟨Z1512,Z5419,Z1512,Z1512⟩,⟨Z2363,(R (R Z6603 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u127 Z3249 127),(R Z7224 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4492,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,Z5556,Z1817,Z1817⟩,⟨(R u49 Z2551 49),Z6815,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,Z7324,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,Z7359,(R u1 Z12 1)⟩,⟨(R Z965 u84 84),Z4537,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1854,Z5605,Z1854,Z1854⟩,⟨(R u113 Z2635 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R Z7638 u94 94),(R u65 Z232 65)⟩,⟨Z1236,Z4765,Z1236,Z1236⟩,⟨Z2015,Z5783,Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R (R Z7019 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4006,(R (R Z7748 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1382,Z5110,Z1382,Z1382⟩,⟨Z2240,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2240,Z2240⟩,⟨Z3092,(R Z7136 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z712,Z4372,Z712,Z712⟩,⟨(R u88 Z1650 88),Z5470,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6652 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7251 u82 82),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7395,(R u65 Z34 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4580,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1894,Z5669,Z1894,Z1894⟩,⟨(R Z2694 u124 124),(R Z6885 u74 74),(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R u86 Z283 86),Z3816,(R (R Z7668 u40 40) u104 104),(R u86 Z283 86)⟩,⟨Z1273,Z4822,Z1273,Z1273⟩,⟨Z2125,(R Z5864 u124 124),Z2125,Z2125⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7045 u74 74) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4044 u124 124),Z7764,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u20 Z1412 20),Z5139,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u76 Z2286 76),Z6326,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3162 127),(R Z7164 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4410,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1751,Z5517,Z1751,Z1751⟩,⟨(R u49 Z2518 49),(R Z6747 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3341,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R (R Z7473 u40 40) u104 104),Z88⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4632,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1924,Z5717,Z1924,Z1924⟩,⟨(R u113 Z2738 113),Z6920,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3863,(R Z7693 u94 94),(R u79 Z328 79)⟩,⟨Z1297,Z4854,Z1297,Z1297⟩,⟨(R u42 Z2146 42),Z6022,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u113 Z2952 113),(R Z7067 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4160,(R (R Z7801 u40 40) u104 104),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1490,Z5161,Z1490,Z1490⟩,⟨Z2344,(R Z6522 u94 94),Z2344,Z2344⟩,⟨(R u126 (R Z3228 u94 94) 126),(R Z7190 u82 82),(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨(R u15 Z762 15),Z4458,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1797,(R Z5540 u124 124),Z1797,Z1797⟩,⟨(R u113 Z2539 113),Z6775,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3420,(R Z7290 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3688,Z7607,(R u20 Z160 20)⟩,⟨(R u88 Z1162 88),(R Z4704 u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1958,(R Z5748 u124 124),Z1958,Z1958⟩,⟨(R u86 Z2783 86),(R Z6989 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3939,(R Z7719 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z4896 u124 124),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2191,(R Z6110 u74 74),Z2191,Z2191⟩,⟨(R u63 Z3023 63),(R Z7115 u74 74),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4324,(R (R Z7827 u40 40) u104 104),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5425,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u126 Z2377 126),Z6626,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3253 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4500,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,Z5573,Z1822,Z1822⟩,⟨(R u113 Z2572 113),Z6823,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,Z7330,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7372,(R u65 Z21 65)⟩,⟨(R u20 Z972 20),Z4542,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1864,Z5614,Z1864,Z1864⟩,⟨Z2652,(R (R Z6867 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z239 65),Z3762,Z7644,(R u65 Z239 65)⟩,⟨Z1248,Z4804,Z1248,Z1248⟩,⟨(R Z2024 u104 104),Z5802,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z7025,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z465,Z4014,(R (R Z7752 u40 40) u104 104),Z465⟩,⟨Z1392,Z5116,Z1392,Z1392⟩,⟨(R u42 Z2244 42),(R Z6218 u82 82),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3096,(R Z7150 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R Z721 u94 94),Z4380,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5479 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2477,(R Z6713 u74 74),Z2477,Z2477⟩,⟨(R u127 Z3299 127),(R Z7255 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,Z7431,(R u1 Z38 1)⟩,⟨Z1038,Z4598,Z1038,Z1038⟩,⟨Z1900,Z5676,Z1900,Z1900⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R (R Z6894 u40 40) u74 74) u104 104),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u86 Z289 86),Z3828,(R (R Z7672 u40 40) u104 104),(R u86 Z289 86)⟩,⟨Z1285,Z4833,Z1285,Z1285⟩,⟨(R Z2133 u106 106),(R Z5962 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2892 88),(R (R Z7049 u74 74) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z551 79),Z4136,Z7768,(R u79 Z551 79)⟩,⟨(R u76 Z1432 76),Z5145,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2316,Z6346,Z2316,Z2316⟩,⟨(R u127 Z3166 127),(R Z7170 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4422,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1761,Z5522,Z1761,Z1761⟩,⟨(R u113 Z2527 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3658,Z7575,(R u65 Z116 65)⟩,⟨Z1129,Z4640,Z1129,Z1129⟩,⟨Z1932,Z5722,Z1932,Z1932⟩,⟨(R u113 Z2745 113),Z6927,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u79 Z340 79)⟩,⟨Z1301,Z4859,Z1301,Z1301⟩,⟨(R u42 Z2150 42),Z6042,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2958 113),(R Z7099 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4172,Z7810,(R u76 (R Z617 u74 74) 76)⟩,⟨(R Z1494 u94 94),Z5167,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u42 Z2349 42),(R (R Z6544 u40 40) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3234 63),(R Z7199 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4472,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,Z5546,Z1808,Z1808⟩,⟨(R u49 Z2543 49),(R Z6782 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,Z7295,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3718,(R (R Z7613 u40 40) u104 104),(R u76 Z178 76)⟩,⟨Z1181,(R Z4716 u124 124),Z1181,Z1181⟩,⟨Z1968,Z5756,Z1968,Z1968⟩,⟨(R u126 Z2793 126),(R (R Z6994 u40 40) u104 104),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨(R u88 Z385 88),Z3959,(R Z7726 u94 94),(R u88 Z385 88)⟩,⟨Z1355,Z5088,Z1355,Z1355⟩,⟨Z2212,(R (R (R Z6142 u40 40) u74 74) u104 104),Z2212,Z2212⟩,⟨(R u63 Z3036 63),(R (R Z7122 u74 74) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z671,Z4336,(R (R Z7831 u40 40) u104 104),Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5439,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u126 Z2388 126),(R (R Z6634 u40 40) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3257 127),(R Z7236 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4508 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1832,(R Z5579 u124 124),Z1832,Z1832⟩,⟨Z2594,(R Z6834 u94 94),Z2594,Z2594⟩,⟨Z3514,Z7338,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R (R Z7381 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u20 Z979 20),(R Z4547 u124 124),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1868,(R Z5650 u124 124),Z1868,Z1868⟩,⟨(R u20 Z2660 20),Z6871,(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨Z260,Z3767,Z7648,Z260⟩,⟨Z1257,Z4809,Z1257,Z1257⟩,⟨Z2029,(R Z5809 u124 124),Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z7032,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4028,Z7756,(R Z480 u12 12)⟩,⟨(R u20 Z1396 20),(R Z5125 u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2250,Z6243,Z2250,Z2250⟩,⟨(R u63 Z3137 63),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4392,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5503,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2493,Z6728,Z2493,Z2493⟩,⟨Z3319,(R Z7260 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7445,(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),Z4606,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1911,(R Z5705 u124 124),Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R Z6901 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z295,Z3832,Z7677,Z295⟩,⟨Z1289,Z4840,Z1289,Z1289⟩,⟨(R u42 Z2138 42),Z5990,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2912,(R Z7055 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z599 76),Z4144,(R (R Z7779 u40 40) u104 104),(R u76 Z599 76)⟩,⟨Z1454,Z5151,Z1454,Z1454⟩,⟨Z2326,Z6454,Z2326,Z2326⟩,⟨(R u126 Z3214 126),(R (R Z7177 u82 82) u94 94),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 Z750 79),Z4436,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,(R Z5530 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2531 113),(R Z6760 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z7282 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7585 u94 94),(R u65 Z127 65)⟩,⟨(R Z1151 u24 24),Z4678,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1942,(R Z5730 u124 124),Z1942,Z1942⟩,⟨Z2765,Z6969,Z2765,Z2765⟩⟩,⟨⟨(R u79 Z346 79),Z3883,(R Z7711 u94 94),(R u79 Z346 79)⟩,⟨Z1305,Z4865,Z1305,Z1305⟩,⟨(R u42 Z2154 42),Z6070,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2969,(R Z7104 u74 74),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z631 15),Z4180,(R (R Z7819 u40 40) u104 104),(R u15 Z631 15)⟩,⟨Z1499,(R Z5181 u124 124),Z1499,Z1499⟩,⟨(R u42 Z2355 42),Z6564,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3241 63),(R Z7219 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4480,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1812,Z5551,Z1812,Z1812⟩,⟨(R u49 Z2547 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,Z7305,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z194,Z3733,Z7619,Z194⟩,⟨(R u88 Z1217 88),Z4755,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z1973 u104 104),Z5765,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u86 Z2799 86) 126),Z7000,(R u126 (R u86 Z2799 86) 126),(R u126 (R u86 Z2799 86) 126)⟩⟩,⟨⟨Z406,Z3992,Z7733,Z406⟩,⟨Z1366,Z5099,Z1366,Z1366⟩,⟨Z2219,(R Z6174 u82 82),Z2219,Z2219⟩,⟨(R u127 Z3061 127),(R (R Z7127 u74 74) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4352,Z7838,Z688⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨(R Z2396 u106 106),(R (R Z6640 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3263 127),(R (R Z7243 u82 82) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z889 u22 22),Z4519,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1841 u40 40),Z5587,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2619,Z6839,Z2619,Z2619⟩,⟨Z3522,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R Z7352 u94 94),(R u1 Z7 1)⟩,⟨Z960,Z4532,Z960,Z960⟩,⟨Z1848,Z5599,Z1848,Z1848⟩,⟨(R u113 Z2632 113),Z6847,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,Z7629,(R u65 Z225 65)⟩,⟨(R u88 Z1228 88),Z4762,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1999 u40 40),Z5779,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2815 63),(R (R Z7016 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4002,Z7744,(R u1 Z426 1)⟩,⟨Z1376,Z5106,Z1376,Z1376⟩,⟨Z2236,(R Z6198 u82 82),Z2236,Z2236⟩,⟨Z3086,(R Z7133 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z694,(R Z4362 u124 124),Z7850,Z694⟩,⟨(R Z1630 u24 24),Z5464,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6648 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7248 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,Z7389,(R u65 Z30 65)⟩,⟨(R u20 Z990 20),Z4572,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1885,(R Z5661 u124 124),Z1885,Z1885⟩,⟨(R u20 Z2667 20),Z6881,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u86 Z276 86),Z3810,(R (R Z7660 u40 40) u104 104),(R u86 Z276 86)⟩,⟨Z1264,Z4817,Z1264,Z1264⟩,⟨(R u42 Z2089 42),Z5853,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z2880 u40 40),(R (R Z7040 u74 74) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z530 15),Z4038,Z7761,(R u15 Z530 15)⟩,⟨(R u20 Z1405 20),Z5135,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2273,Z6318,Z2273,Z2273⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7160 u74 74),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4406,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u42 Z1729 42),Z5511,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2505 u104 104),(R (R (R Z6741 u40 40) u74 74) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3326,(R Z7268 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R (R Z7469 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u86 Z1058 86),(R Z4616 u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1920,Z5713,Z1920,Z1920⟩,⟨(R u113 Z2727 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R Z7689 u94 94),(R u15 Z309 15)⟩,⟨Z1294,Z4850,Z1294,Z1294⟩,⟨(R u42 Z2143 42),Z6006,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2943 113),(R Z7062 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z610 76),Z4154,(R (R Z7798 u40 40) u104 104),(R u76 Z610 76)⟩,⟨Z1470,Z5157,Z1470,Z1470⟩,⟨Z2339,(R (R (R Z6506 u40 40) u94 94) u104 104),Z2339,Z2339⟩,⟨(R u126 (R Z3225 u94 94) 126),(R Z7184 u82 82),(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨Z758,Z4452,Z758,Z758⟩,⟨Z1789,Z5537,Z1789,Z1789⟩,⟨(R u113 Z2536 113),(R Z6768 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,(R Z7287 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3682,Z7599,Z141⟩,⟨(R u88 Z1158 88),Z4696,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1955,Z5744,Z1955,Z1955⟩,⟨(R (R Z2779 u22 22) u62 62),(R Z6984 u94 94),(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩⟩,⟨⟨(R Z374 u24 24),Z3926,(R (R (R Z7716 u40 40) u94 94) u104 104),(R Z374 u24 24)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z4892 u124 124),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u42 Z2159 42),Z6094,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u126 Z3009 126),(R Z7112 u74 74),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4318,(R (R Z7824 u40 40) u104 104),(R u79 Z648 79)⟩,⟨(R (R Z1522 u22 22) u62 62),Z5420,(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨(R u42 Z2366 42),(R (R Z6604 u40 40) u104 104),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3250 127),(R Z7226 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4494,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1818,(R Z5557 u124 124),Z1818,Z1818⟩,⟨(R u113 Z2568 113),Z6817,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3491,(R (R Z7325 u40 40) u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,Z7360,(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z4538,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1858,(R Z5606 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2636 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R Z7640 u94 94),(R u65 Z233 65)⟩,⟨Z1239,(R Z4766 u124 124),Z1239,Z1239⟩,⟨Z2016,(R Z5784 u124 124),Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R (R Z7020 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4007,(R (R Z7749 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1388,Z5111,Z1388,Z1388⟩,⟨Z2241,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2241,Z2241⟩,⟨Z3093,(R (R (R Z7138 u40 40) u74 74) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4374,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z1655 u94 94),(R Z5471 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2454,Z6666,Z2454,Z2454⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7252 u82 82),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7396,Z35⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4582 u124 124),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1896,(R Z5670 u124 124),Z1896,Z1896⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6890 u74 74) u94 94),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u86 Z285 86),Z3817,(R (R Z7669 u40 40) u104 104),(R u86 Z285 86)⟩,⟨Z1274,Z4823,Z1274,Z1274⟩,⟨Z2128,(R Z5866 u124 124),Z2128,Z2128⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4130,Z7765,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1421,Z5142,Z1421,Z1421⟩,⟨(R (R Z2289 u106 106) u124 124),Z6334,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3163 127),(R Z7166 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4412,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1754,Z5518,Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6748 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,Z7479,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4634,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1929,Z5719,Z1929,Z1929⟩,⟨(R u113 Z2739 113),(R Z6921 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3864,(R Z7694 u94 94),(R u79 Z331 79)⟩,⟨Z1298,Z4855,Z1298,Z1298⟩,⟨(R u42 Z2147 42),Z6026,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u113 Z2953 113),(R (R Z7071 u74 74) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4166,(R (R Z7802 u40 40) u104 104),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1491,Z5162,Z1491,Z1491⟩,⟨Z2345,Z6540,Z2345,Z2345⟩,⟨(R u126 (R Z3229 u94 94) 126),(R (R Z7191 u82 82) u94 94),(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨(R u15 Z766 15),Z4460,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1798,Z5542,Z1798,Z1798⟩,⟨(R u113 Z2540 113),Z6776,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R Z7291 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3708,Z7608,(R Z163 u12 12)⟩,⟨(R u88 Z1165 88),Z4710,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1959,(R Z5750 u124 124),Z1959,Z1959⟩,⟨(R u126 (R u86 Z2788 86) 126),(R Z6990 u94 94),(R u126 (R u86 Z2788 86) 126),(R u126 (R u86 Z2788 86) 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3950,(R Z7722 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z4898,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2198,(R (R Z6126 u74 74) u94 94),Z2198,Z2198⟩,⟨(R u63 Z3024 63),(R Z7117 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4326,(R (R Z7828 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5427,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u126 Z2382 126),(R (R Z6630 u40 40) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3254 127),(R Z7232 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4502,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1826,Z5574,Z1826,Z1826⟩,⟨(R u113 Z2573 113),Z6826,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3508,Z7331,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7378 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),Z4544,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1865 u104 104),(R Z5615 u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u20 Z2654 20),(R (R Z6868 u40 40) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z247,Z3763,(R (R Z7645 u40 40) u104 104),Z247⟩,⟨Z1251,Z4805,Z1251,Z1251⟩,⟨(R Z2025 u104 104),Z5803,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),Z7027,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u42 Z466 42),Z4016,(R (R Z7753 u40 40) u104 104),(R u42 Z466 42)⟩,⟨Z1393,Z5117,Z1393,Z1393⟩,⟨(R u42 Z2245 42),(R Z6222 u82 82),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3097,(R (R (R Z7152 u40 40) u74 74) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4384,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5486 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2478 u40 40),(R Z6714 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3300 127),(R Z7256 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R Z7434 u94 94),(R u1 Z39 1)⟩,⟨(R Z1044 u22 22),Z4600,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1901,Z5677,Z1901,Z1901⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6898 u74 74),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u86 Z290 86),Z3829,Z7673,(R u86 Z290 86)⟩,⟨Z1286,Z4834,Z1286,Z1286⟩,⟨(R Z2134 u106 106),Z5970,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2898 88),(R (R Z7050 u74 74) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z555 79),Z4138,Z7770,(R u79 Z555 79)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5146 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2317,Z6410,Z2317,Z2317⟩,⟨(R u126 Z3208 126),(R Z7171 u74 74),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z747 79),Z4426,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1762 u106 106),Z5523,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2528 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z7278 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3660,Z7577,(R u65 Z117 65)⟩,⟨Z1141,(R Z4642 u124 124),Z1141,Z1141⟩,⟨Z1933,(R Z5723 u124 124),Z1933,Z1933⟩,⟨Z2750,Z6929,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u79 Z341 79)⟩,⟨Z1302,Z4862,Z1302,Z1302⟩,⟨(R u42 Z2151 42),Z6050,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2961,(R (R (R Z7100 u40 40) u74 74) u104 104),Z2961,Z2961⟩⟩,⟨⟨Z618,Z4174,Z7813,Z618⟩,⟨(R Z1495 u94 94),Z5168,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2350,Z6546,Z2350,Z2350⟩,⟨(R u63 Z3235 63),(R Z7215 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4474,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z5547,Z1809,Z1809⟩,⟨(R u49 Z2544 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R Z7296 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3719,(R (R Z7614 u40 40) u104 104),(R u76 Z182 76)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4724 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z1969,Z5757,Z1969,Z1969⟩,⟨(R u126 (R u86 Z2794 86) 126),Z6997,(R u126 (R u86 Z2794 86) 126),(R u126 (R u86 Z2794 86) 126)⟩⟩,⟨⟨(R u88 Z391 88),Z3978,(R Z7727 u94 94),(R u88 Z391 88)⟩,⟨Z1362,Z5092,Z1362,Z1362⟩,⟨Z2214,(R (R (R Z6143 u40 40) u74 74) u104 104),Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R (R Z7123 u74 74) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z676,Z4340,(R (R Z7832 u40 40) u104 104),Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5440,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2389,(R (R Z6635 u40 40) u104 104),Z2389,Z2389⟩,⟨(R u127 Z3259 127),(R Z7237 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4516,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1833,Z5581,Z1833,Z1833⟩,⟨(R u49 Z2597 49),(R Z6835 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3515,Z7341,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R (R Z7382 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u20 Z980 20),(R Z4548 u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1869 u104 104),Z5653,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u20 Z2662 20),Z6873,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨Z262,Z3769,Z7649,Z262⟩,⟨Z1259,Z4810,Z1259,Z1259⟩,⟨Z2083,(R Z5812 u124 124),Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z7035,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z512,Z4030,Z7757,Z512⟩,⟨Z1398,Z5128,Z1398,Z1398⟩,⟨(R u42 Z2253 42),(R (R Z6266 u40 40) u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 Z3138 63),(R (R (R Z7156 u40 40) u74 74) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4398,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5504 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2501 u104 104),(R (R Z6731 u74 74) u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3320,(R Z7261 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R (R Z7446 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u86 Z1051 86),Z4608,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1912,Z5708,Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R Z6905 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3847,Z7679,Z300⟩,⟨Z1290,Z4844,Z1290,Z1290⟩,⟨(R u42 Z2139 42),Z5994,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u49 Z2920 49),(R (R Z7057 u74 74) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z600 76),Z4146,(R (R Z7780 u40 40) u104 104),(R u76 Z600 76)⟩,⟨Z1455,Z5152,Z1455,Z1455⟩,⟨Z2327,(R (R Z6466 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u126 Z3215 126),(R Z7178 u82 82),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z751 79),Z4440,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,Z5532,Z1782,Z1782⟩,⟨(R u113 Z2532 113),(R Z6761 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,(R Z7283 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,(R Z7587 u94 94),(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),Z4680,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1943,Z5739,Z1943,Z1943⟩,⟨(R (R Z2775 u22 22) u62 62),(R (R Z6975 u40 40) u104 104),(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩⟩,⟨⟨Z349,Z3884,(R (R (R Z7712 u40 40) u94 94) u104 104),Z349⟩,⟨Z1306,(R Z4866 u124 124),Z1306,Z1306⟩,⟨(R u42 Z2155 42),(R (R Z6075 u40 40) u104 104),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u42 Z2979 42),(R Z7105 u74 74),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4182 u124 124),(R (R Z7820 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1501,Z5183,Z1501,Z1501⟩,⟨Z2357,Z6566,Z2357,Z2357⟩,⟨(R u63 Z3244 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4482,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1813,Z5553,Z1813,Z1813⟩,⟨(R u49 Z2548 49),Z6812,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,Z7320,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3735,Z7622,(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),Z4756,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1974 u104 104),(R Z5766 u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2806,(R (R Z7009 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z408 1),Z3994,(R (R Z7734 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1369,(R Z5100 u124 124),Z1369,Z1369⟩,⟨Z2223,(R Z6182 u82 82),Z2223,Z2223⟩,⟨(R u127 Z3062 127),(R Z7129 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4354,Z7839,Z689⟩,⟨Z1622,Z5455,Z1622,Z1622⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6642 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R (R Z7244 u82 82) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z917,Z4520,Z917,Z917⟩,⟨(R Z1843 u40 40),Z5589,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2621 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,(R Z7348 u94 94),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39143 ok39143)
