import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s28222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080953530431176720) (lf 111063828348996) (lf 57349)) (node (lf 1053944578863022218) (lf 9150593946049359642640) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920488879339913230) (lf 8855419040162426601526) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1117027414004498612) (lf 14764703752) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 15944059559947) (lf 1008913530592428078) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852171285) (lf 8265042148516679974936) (lf 7852171285) (lf 7852171285)) (node (lf 12691792317210438467608) (lf 1008916276016054344) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8658067553) (lf 8117477196528920117260) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268876947) (lf 927851487487967304) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860061) (lf 918839882200645660) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 1062954524816015372) (lf 1876131) (lf 1876131)) (node (lf 3408175) (lf 990889780730806308) (lf 3408175) (lf 3408175))) (node (node (lf 270351) (lf 8043465042451602014224) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 8855446057362144362542) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 13556768842) (lf 8389501005) (lf 8389501005)) (node (lf 3293533) (lf 882798991359115306) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1204363) (lf 918841536568459288) (lf 8707773038774536716358) (lf 1204363)) (node (lf 11142328850567594852366) (lf 1080947480969052184) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698569875) (lf 900822188377571386) (lf 14698569875) (lf 14698569875)) (node (lf 8121131097) (lf 9395535884) (lf 8121131097) (lf 8121131097))) (node (node (lf 5301739535) (lf 98966986260532) (lf 5301739535) (lf 5301739535)) (node (lf 3691405335) (lf 927825094444171288) (lf 3691405335) (lf 3691405335)) (node (lf 1810525) (lf 9150548944137946316878) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 882786895388770324) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 1080976071694614604) (lf 14429642899) (lf 14429642899)) (node (lf 12886450356) (lf 1008918473160097820) (lf 12886450356) (lf 12886450356)) (node (lf 7852564517) (lf 122607492284452) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 13288128548) (lf 3522875) (lf 3522875))) (node (node (lf 1564827) (lf 6862972500923845558288) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 7527136372163099492404) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194319) (lf 115461539430482) (lf 16175194319) (lf 16175194319)) (node (lf 3441009) (lf 8707709977384637136946) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000375941) (lf 100066497314844) (lf 134154512400466) (lf 10000375941)) (node (lf 1466419) (lf 7527082313574408159256) (lf 1466419) (lf 1466419)) (node (lf 134155184259220) (lf 7896125303430559924288) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727329366109) (lf 8117333081340843999244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1224996691971784712) (lf 107214598537270) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4362510361) (lf 864786790262095900) (lf 4362510361) (lf 4362510361)) (node (lf 123709890977997) (lf 9150666044325327929434) (lf 123709890977997) (lf 123709890977997)) (node (lf 3522833) (lf 7748434233061047418900) (lf 3522833) (lf 3522833))) (node (node (lf 87971199107220) (lf 1080981571400237142) (lf 87971199107220) (lf 87971199107220)) (node (lf 1597507) (lf 131949717749788) (lf 1597507) (lf 1597507)) (node (lf 1974503) (lf 882810541734133802) (lf 1974503) (lf 1974503)) (node (lf 3293511) (lf 1062970465587003428) (lf 3293511) (lf 3293511))) (node (node (lf 6510092321) (lf 7084369458605781860368) (lf 6510092321) (lf 6510092321)) (node (lf 8634058123378647646346) (lf 8855355988668131672116) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974509) (lf 882786895388639240) (lf 1974509) (lf 1974509)) (node (lf 3416479) (lf 134152364916786) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205143286557491204) (lf 10939760668) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929043885775664726162) (lf 819738703387082776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 8265060189303468556360) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105595) (lf 9002857861673805905932) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 918839888039215168) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 1080962874132037660) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450662432) (lf 778248) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3522847) (lf 129749620146212) (lf 3522847) (lf 3522847))) (node (node (lf 14698111115) (lf 1117024659922944112) (lf 14698111115) (lf 14698111115)) (node (lf 15369576645) (lf 837765196524503086) (lf 15369576645) (lf 15369576645)) (node (lf 16040960235) (lf 12617244732) (lf 16040960235) (lf 16040960235)) (node (lf 3277139) (lf 720934) (lf 3277139) (lf 3277139))) (node (node (lf 30239724199943) (lf 8043681215233716191248) (lf 30239724199943) (lf 30239724199943)) (node (lf 130306960629963) (lf 7084387493895012302902) (lf 130306960629963) (lf 130306960629963)) (node (lf 16309182643) (lf 1062942977795899400) (lf 16309182643) (lf 16309182643)) (node (lf 810737552788455440) (lf 115461338054716) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 155655) (lf 89620398440472) (lf 8707773037675025088580) (lf 155655)) (node (lf 7315218469) (lf 1116971880747565072) (lf 7315218469) (lf 7315218469)) (node (lf 1071978770998050958) (lf 9150666024534118629430) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 666609713080860684) (lf 7986667575) (lf 7986667575))) (node (node (lf 5167521805) (lf 95668451377198) (lf 5167521805) (lf 5167521805)) (node (lf 64324987297813) (lf 7600977376260437671960) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626206978123) (lf 8265105227498765598796) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034753) (lf 120955675049996) (lf 8658034753) (lf 8658034753))) (node (node (lf 12147957909) (lf 1008916278633300040) (lf 12147957909) (lf 12147957909)) (node (lf 4362575901) (lf 105561438289948) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 860285395295158292) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 12616957988) (lf 3162419) (lf 3162419))) (node (node (lf 778267) (lf 684626316519211024) (lf 778267) (lf 778267)) (node (lf 1646665) (lf 1116988373421981742) (lf 1646665) (lf 1646665)) (node (lf 1080994218402152652) (lf 1564760) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3440993) (lf 9002902914162754109482) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 981891931351760920) (lf 129755660517446) (lf 1597587)) (node (lf 1071961176664260750) (lf 6715398552731947221016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832787653) (lf 9150593969139103825978) (lf 14832787653) (lf 14832787653)) (node (lf 140754200477940) (lf 1062926485121433612) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13892722831) (lf 878307492667850806) (lf 13892722831) (lf 13892722831)) (node (lf 65424633159703) (lf 963853891463200792) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605901) (lf 8265123247394833252438) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293443) (lf 81369766330388) (lf 3293443) (lf 3293443))) (node (node (lf 7896026202252887867526) (lf 112163273277516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516151) (lf 1008923970718318620) (lf 516151) (lf 516151)) (node (lf 1876165) (lf 1564708) (lf 1876165) (lf 1876165)) (node (lf 3473729) (lf 1098987168514752548) (lf 3473729) (lf 3473729))) (node (node (lf 1564815) (lf 783705508321542160) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 8855301945472603127860) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 666609712007053320) (lf 16040911023) (lf 16040911023)) (node (lf 3539313) (lf 107764085456946) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1105927) (lf 107215269134364) (lf 129757136912476) (lf 1105927)) (node (lf 92487031319406406334308386) (lf 8264952076524132401176) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761367) (lf 9150503900445091135552) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 7305712370893166362636) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87970662170764) (lf 918841538850160698) (lf 87970662170764) (lf 87970662170764)) (node (lf 1405189058061565976) (lf 1008901980485435420) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 794719) (lf 1080987064193646688) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 7748479269057321205780) (lf 3293461) (lf 3293461))) (node (node (lf 10738671764) (lf 1008926174237950042) (lf 10738671764) (lf 10738671764)) (node (lf 680003) (lf 8264952088618760306734) (lf 680003) (lf 680003)) (node (lf 2040037) (lf 1099000916034355242) (lf 2040037) (lf 2040037)) (node (lf 3162443) (lf 846770192460890150) (lf 3162443) (lf 3162443))) (node (node (lf 12953329809) (lf 8855256889685120040976) (lf 12953329809) (lf 12953329809)) (node (lf 59928551710789) (lf 927840487606960180) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255348851) (lf 103358119837704) (lf 8255348851) (lf 8255348851)) (node (lf 3539325) (lf 7453367414664683094076) (lf 3539325) (lf 3539325)))) (node (node (node (lf 5033271307) (lf 878301994572759086) (lf 5033271307) (lf 5033271307)) (node (lf 4094074931) (lf 7379562404179991855128) (lf 4094074931) (lf 4094074931)) (node (lf 1108007568553853078) (lf 8855365006862502707272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105535) (lf 7748515293456293724172) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 963877535526600768) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 900819985864507420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 14965997576) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260709) (lf 891806189405683748) (lf 3260709) (lf 3260709))) (node (node (lf 51129237069837) (lf 136350381604984) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 864786794288775214) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1004411581708681284) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 129749620555814) (lf 3408215) (lf 3408215))) (node (node (lf 10847144912192639614982) (lf 900799098633388048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793800333) (lf 7600923349557583544374) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867061) (lf 103359999082504) (lf 68727597867061) (lf 68727597867061)) (node (lf 837759150552727568) (lf 134153036005436) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1138821) (lf 878300893584719896) (lf 129755526299716) (lf 1138821)) (node (lf 4093943821) (lf 837753097467166744) (lf 4093943821) (lf 4093943821)) (node (lf 12470512453668972421186) (lf 7527136375461634375738) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130743) (lf 7748299120674179547148) (lf 16712130743) (lf 16712130743))) (node (node (lf 79174300680324) (lf 918841538447507508) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702859460757) (lf 8855355973274968883224) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510733439179) (lf 8265123241897275113548) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018097) (lf 9002956940865608237068) (lf 17249018097) (lf 17249018097))) (node (node (lf 3691192343) (lf 1080973874818842696) (lf 3691192343) (lf 3691192343)) (node (lf 8389107765) (lf 981894675969933340) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 12819005460) (lf 1990851) (lf 1990851)) (node (lf 3178809) (lf 1098981670956531748) (lf 3178809) (lf 3178809))) (node (node (lf 86441664369572614215221262) (lf 864770297587531792) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933166948361) (lf 7896026217641687826484) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 14764728412) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 134151828045866) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483101701) (lf 1080971123154092056) (lf 120959835799626) (lf 2483101701)) (node (lf 12953444497) (lf 7895990173451506008088) (lf 12953444497) (lf 12953444497)) (node (lf 14161584277) (lf 7600959383852160712768) (lf 14161584277) (lf 14161584277)) (node (lf 8255135803) (lf 76971719835660) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706439) (lf 963877534855512118) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974220161174) (lf 8855446045267516456984) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555702301) (lf 9150593984532266614870) (lf 53332555702301) (lf 53332555702301)) (node (lf 3211529) (lf 7305676346494193844244) (lf 3211529) (lf 3211529))) (node (node (lf 2214797333) (lf 1008919579315667022) (lf 2214797333) (lf 2214797333)) (node (lf 1564855) (lf 1008926169741606940) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 5906096164) (lf 7986798663) (lf 7986798663)) (node (lf 3178821) (lf 720932) (lf 3178821) (lf 3178821))) (node (node (lf 2214830097) (lf 7379508356586416799760) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 7600959377255090946100) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723052) (lf 882782497342062600) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342709) (lf 7453376416366379712562) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4765048839) (lf 117660831105052) (lf 1099008059235991640) (lf 4765048839)) (node (lf 100617462112403) (lf 7084369463003828371480) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426915254343) (lf 9150548936441364922432) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792886373586534460) (lf 9002812825677532119052) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3422724115) (lf 1008908582051905594) (lf 3422724115) (lf 3422724115)) (node (lf 94902964506261946789871642) (lf 819754091852234780) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 105012755791880) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 129752305074196) (lf 3391773) (lf 3391773))) (node (node (lf 6107144219) (lf 119857707188314) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 8264961095818015064110) (lf 1728707) (lf 1728707)) (node (lf 1974473) (lf 1004411580500721714) (lf 1974473) (lf 1974473)) (node (lf 3342667) (lf 12616957990) (lf 3342667) (lf 3342667))) (node (node (lf 1335331) (lf 837748703850086416) (lf 1335331) (lf 1335331)) (node (lf 59928551710733) (lf 9150566944242804670516) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 5905874952) (lf 16577896691) (lf 16577896691)) (node (lf 3506559) (lf 8707746011679214305340) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11476770955) (lf 900827139535339566) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834789) (lf 8043645190834743672856) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348761) (lf 9150548940839411433544) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023663) (lf 9002893890470824935436) (lf 2023663) (lf 2023663))) (node (node (lf 29139004465171) (lf 1008913531800387648) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575931) (lf 864793387331960860) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 122604942032908) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 1098971775351734308) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569869) (lf 6641512492847125954576) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 8855337970971087274030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 1004418178778546244) (lf 15772246187) (lf 15772246187)) (node (lf 3277145) (lf 7453331375972059414570) (lf 3277145) (lf 3277145))) (node (node (lf 90068884532267569981440010) (lf 8043708236831480463376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990904631520952460) (lf 864791192335286326) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13724918087124272316468) (lf 107758045659144) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 900827137522073616) (lf 1098981670956761148) (lf 900827137522073616) (lf 900827137522073616))))) (node (node (node (node (lf 1138823) (lf 878307490654584856) (lf 1062957271447437380) (lf 1138823)) (node (lf 1351139265865924620) (lf 927825091356753944) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 14698602707) (lf 7527172404258653405242) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 801717702841630732) (lf 16577781943) (lf 16577781943))) (node (node (lf 112159649513604) (lf 1008905283517022260) (lf 112159649513604) (lf 112159649513604)) (node (lf 1098981675319574676) (lf 8043708241229526974488) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8191345281055680184474) (lf 9150593979034708475980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248952513) (lf 8707854071681992327180) (lf 17248952513) (lf 17248952513))) (node (node (lf 10268893319) (lf 927853686511222860) (lf 10268893319) (lf 10268893319)) (node (lf 105565801365684) (lf 109959484866588) (lf 105565801365684) (lf 105565801365684)) (node (lf 7852630117) (lf 1098983322371915796) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 107758045659172) (lf 3359035) (lf 3359035))) (node (node (lf 1564833) (lf 1008885487810871312) (lf 1564833) (lf 1564833)) (node (lf 13490503876) (lf 7084387492795500675124) (lf 13490503876) (lf 13490503876)) (node (lf 7449960495) (lf 15839518828) (lf 7449960495) (lf 7449960495)) (node (lf 3244397) (lf 8707854088174666743850) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630618117) (lf 107212585271320) (lf 8707854105766852788298) (lf 4630618117)) (node (lf 1974465) (lf 783709906368053272) (lf 1974465) (lf 1974465)) (node (lf 16443482261) (lf 8855337980866691924032) (lf 16443482261) (lf 16443482261)) (node (lf 16846250171) (lf 7305676342096147333132) (lf 16846250171) (lf 16846250171))) (node (node (lf 9346855575561) (lf 1080971125167358006) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120623157) (lf 1080947481775046680) (lf 8120623157) (lf 8120623157)) (node (lf 12839366271999406604316) (lf 1117010363654537302) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3375377) (lf 8707628896098669903892) (lf 3375377) (lf 3375377))) (node (node (lf 2214797321) (lf 981902379597906006) (lf 2214797321) (lf 2214797321)) (node (lf 12953559201) (lf 1080987063388209180) (lf 12953559201) (lf 12953559201)) (node (lf 2023655) (lf 122608700391462) (lf 2023655) (lf 2023655)) (node (lf 3342661) (lf 1098993765584617508) (lf 3342661) (lf 3342661))) (node (node (lf 4362346521) (lf 8264952072126085890064) (lf 4362346521) (lf 4362346521)) (node (lf 129207314768011) (lf 8855337974269622157364) (lf 129207314768011) (lf 129207314768011)) (node (lf 202318730371182) (lf 1098955282677071880) (lf 202318730371182) (lf 202318730371182)) (node (lf 3187075) (lf 111062620389426) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 123158389325852) (lf 13745036271623) (lf 13745036271623)) (node (lf 133603213631667) (lf 7896026202248525037592) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 9150666030031676768320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007727) (lf 103363488743436) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 102265521143866) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 918833285130780700) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 122607492284424) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 97859890626596) (lf 3359007) (lf 3359007))) (node (node (lf 6107389979) (lf 1117015863829921888) (lf 6107389979) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 7527109347266800336942) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742795) (lf 1099000916571226162) (lf 7315742795) (lf 7315742795)) (node (lf 3490127) (lf 13153894438) (lf 3490127) (lf 3490127))) (node (node (lf 417827) (lf 9150449830861283524624) (lf 417827) (lf 417827)) (node (lf 59929625468941) (lf 1008905280899776564) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880275) (lf 846770192460890120) (lf 16577880275) (lf 16577880275)) (node (lf 131952334995523) (lf 9002902924058358759484) (lf 131952334995523) (lf 131952334995523)))) (node (node (node (lf 13624369291) (lf 963865988708352046) (lf 13624369291) (lf 13624369291)) (node (lf 4094074917) (lf 864774699660869656) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769417) (lf 9150566955237920948296) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445859000902036996286) (lf 8707754992490189996044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182836929063844724740) (lf 1116999922857476160) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064504349) (lf 1008908577555300380) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 12818939916) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 909824986230177828) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280076) (lf 7379382255796850196496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 8265069182209072152622) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930637) (lf 13288333382) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539291) (lf 8707709972986590625834) (lf 3539291) (lf 3539291))) (node (node (lf 129205167022219) (lf 963849493416689680) (lf 129205167022219) (lf 129205167022219)) (node (lf 1062970472097415308) (lf 900819989354315830) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443662517) (lf 1062958370958917640) (lf 16443662517) (lf 16443662517)) (node (lf 963859940119330832) (lf 7453376426261984362564) (lf 963859940119330832) (lf 963859940119330832)))))) (node (node (node (node (node (lf 90117) (lf 1116982327450206224) (lf 7748542345840383574084) (lf 90117)) (node (lf 8633913991695749628042) (lf 1008885489690476560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717255) (lf 8855446061760190873654) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 15838576648) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559941) (lf 1080959579020197934) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538661720085) (lf 8855337958876459368472) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900403601495359512) (lf 9150666034429723279432) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8658067521) (lf 8707773006888699510796) (lf 8658067521) (lf 8658067521))) (node (node (lf 12147925139) (lf 963880282359513160) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 981890277923356700) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 1099000914021089292) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 1062947375842476068) (lf 3457327) (lf 3457327))) (node (node (lf 516129) (lf 8264825971336519286800) (lf 516129) (lf 516129)) (node (lf 8486430125394151096454) (lf 9150593962542034059310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630630988) (lf 14966931530) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3318163) (lf 8707746001783609655338) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 927848735823216664) (lf 115462009143366) (lf 1335435)) (node (lf 11142328850567594819598) (lf 1116976278524887064) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309182611) (lf 9150548933142830039098) (lf 16309182611) (lf 16309182611)) (node (lf 13872528070710259515480) (lf 945832893064970252) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 5301985295) (lf 107214464319540) (lf 5301985295) (lf 5301985295)) (node (lf 3691307031) (lf 8265105198911463276568) (lf 3691307031) (lf 3691307031)) (node (lf 53332555817037) (lf 8855419053356566134862) (lf 53332555817037) (lf 53332555817037)) (node (lf 3219847) (lf 891794094777729044) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 1080976073842098252) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 1080976068271767580) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 122608163455012) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 945864778902454308) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 7379481334988652527632) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 7600923348458071916596) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943823) (lf 1098993765584617535) (lf 16040943823) (lf 16040943823)) (node (lf 3457393) (lf 9002857882564526833714) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 107214597963804) (lf 14764703832) (lf 13221601413)) (node (lf 32439284441139) (lf 7600869289869380583448) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154513055892) (lf 8043699256020504772672) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727329366077) (lf 9002776796880513089548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1224996691971768328) (lf 864793393975787578) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8120705077) (lf 900815587817930780) (lf 8120705077) (lf 8120705077)) (node (lf 14832853197) (lf 1080983765658763354) (lf 14832853197) (lf 14832853197)) (node (lf 3391763) (lf 8707664924895688933396) (lf 3391763) (lf 3391763))) (node (node (lf 87971199107220) (lf 1117010366271782998) (lf 87971199107220) (lf 87971199107220)) (node (lf 565315) (lf 136347764326428) (lf 565315) (lf 565315)) (node (lf 2040039) (lf 11409285162) (lf 2040039) (lf 2040039)) (node (lf 3342663) (lf 1098999263142838308) (lf 3342663) (lf 3342663))) (node (node (lf 10805780625) (lf 7600878292670588829712) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478159274122) (lf 9150503893848021368884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105585) (lf 9932275720) (lf 2105585) (lf 2105585)) (node (lf 3441021) (lf 9002956961756329164850) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205143287027277830) (lf 13087244316) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8929061900174174208146) (lf 7084387477402337886232) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951430) (lf 8855355999663247949896) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105591) (lf 7305793435686459179020) (lf 2105591) (lf 2105591))) (node (node (lf 14161191059) (lf 918841539252813888) (lf 14161191059) (lf 14161191059)) (node (lf 7010609527555859234970) (lf 1116991671687872540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668572) (lf 1826824) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178789) (lf 801734195516096548) (lf 3178789) (lf 3178789))) (node (node (lf 14698373275) (lf 1117024662070427760) (lf 14698373275) (lf 14698373275)) (node (lf 13490495621) (lf 7379562416274619760686) (lf 13490495621) (lf 13490495621)) (node (lf 16846266603) (lf 990896933999181884) (lf 16846266603) (lf 16846266603)) (node (lf 3293523) (lf 14764703782) (lf 3293523) (lf 3293523))) (node (node (lf 56628540203047) (lf 8265042144118633463824) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 8264979114614571089974) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056519836713138) (lf 11945787400) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 878300893047848976) (lf 12617187388) (lf 878300893047848976) (lf 878300893047848976))))) (node (node (node (node (lf 155659) (lf 107212584484888) (lf 115461874925636) (lf 155659)) (node (lf 4093992973) (lf 783709901133414424) (lf 4093992973) (lf 4093992973)) (node (lf 1071978770998018190) (lf 1080963974449463350) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 6272559594774731063308) (lf 16712130803) (lf 16712130803))) (node (node (lf 5167620109) (lf 837768497676632116) (lf 5167620109) (lf 5167620109)) (node (lf 103915996995733) (lf 7896125281440327368728) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133398212635) (lf 8855401037858544992332) (lf 51133398212635) (lf 51133398212635)) (node (lf 8657969249) (lf 129751768203276) (lf 8657969249) (lf 8657969249))) (node (node (lf 12147925125) (lf 1008916280780783688) (lf 12147925125) (lf 12147925125)) (node (lf 8389140541) (lf 918844280247222300) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 860290892853379092) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 103359999082532) (lf 3277107) (lf 3277107))) (node (node (lf 188431) (lf 783705503086903312) (lf 188431) (lf 188431)) (node (lf 48933166964805) (lf 6863008549512073887796) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957302051020) (lf 778328) (lf 131957302051020) (lf 131957302051020)) (node (lf 3473761) (lf 11409227818) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7158066364012550996100) (lf 1008895936929988632) (lf 134153707094086) (lf 7158066364012550996100)) (node (lf 1581231) (lf 7084333434206809341976) (lf 1581231) (lf 1581231)) (node (lf 16443482323) (lf 1008908579434659898) (lf 16443482323) (lf 16443482323)) (node (lf 2056315) (lf 1098955282677268492) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 900827140072210486) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 8265123213309972791320) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398229021) (lf 9150566962934502342742) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326211) (lf 1062930883167944724) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 963883583041880142) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 1080981565829988380) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 778276) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 13556596772) (lf 3506497) (lf 3506497))) (node (node (lf 8191210140627507527822) (lf 6715425569931664982032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 9150449850652492824628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 76968229961736) (lf 16040714415) (lf 16040714415)) (node (lf 3178869) (lf 7748515314347014651954) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2617319431) (lf 109964249595932) (lf 134155183489116) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 8855247886883911794712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587207) (lf 918839885421969472) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658288700) (lf 97865930522636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1204243) (lf 927843788759089210) (lf 1204243) (lf 1204243)) (node (lf 1405189058732654616) (lf 1080959575597105180) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 778331) (lf 1117015861212676192) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 846758099712180244) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 1008926176385433690) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 9150395804158429397038) (lf 1614019) (lf 1614019)) (node (lf 1876169) (lf 860290894866645042) (lf 1876169) (lf 1876169)) (node (lf 3195211) (lf 1062942977795899430) (lf 3195211) (lf 3195211))) (node (node (lf 15100813457) (lf 9150404794865009737744) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 8265105214304626065460) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 107756703219720) (lf 7852679251) (lf 7852679251)) (node (lf 3359103) (lf 107764756545596) (lf 3359103) (lf 3359103)))) (node (node (node (lf 5033517067) (lf 837765199141748782) (lf 5033517067) (lf 5033517067)) (node (lf 3557187621) (lf 7527136356769936703512) (lf 3557187621) (lf 3557187621)) (node (lf 9076798001593970114710) (lf 927851482723237960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 882782498684698636) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 981890282822516800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 918834384642424860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589668512) (lf 134153237331976) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309861) (lf 11408850980) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 136352529088632) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 7896107279136445759534) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 13154902084) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 6936777505910978658346) (lf 3424599) (lf 3424599))) (node (node (lf 1400875) (lf 7896125277042280857616) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 8265006136212335362102) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528306044981) (lf 990895278289027080) (lf 66528306044981) (lf 66528306044981)) (node (lf 864780748316999696) (lf 9002956967253887303740) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 1204357) (lf 819744752580083736) (lf 134153572876356) (lf 1204357)) (node (lf 7315365925) (lf 864774695634042904) (lf 7315365925) (lf 7315365925)) (node (lf 12470404365078690807826) (lf 8265006138411358617658) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 666609716570521612) (lf 16577880279) (lf 16577880279))) (node (node (lf 918813498284261508) (lf 963877534721294388) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103366241173652) (lf 9150503878454858579992) (lf 103366241173652) (lf 103366241173652)) (node (lf 121510733439131) (lf 9150566957436944203852) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018081) (lf 990868890010189836) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838675991) (lf 1117002669690388552) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810909) (lf 1008916274136809500) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 9932890132) (lf 1990819) (lf 1990819)) (node (lf 3211577) (lf 891820483057057828) (lf 3211577) (lf 3211577))) (node (node (lf 1319067) (lf 900799095143366672) (lf 1319067) (lf 1319067)) (node (lf 1477229061188665352) (lf 8264961099116549947444) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7584211023) (lf 14967079004) (lf 7584211023) (lf 7584211023)) (node (lf 3195235) (lf 8707809052178392956970) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630585349) (lf 1116982327987077144) (lf 129755928952906) (lf 4630585349)) (node (lf 16174817455) (lf 8264925054926368129048) (lf 16174817455) (lf 16174817455)) (node (lf 16443400341) (lf 7896107289032050409536) (lf 16443400341) (lf 16443400341)) (node (lf 16846315739) (lf 1062926485121449996) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 981884785264377910) (lf 13892968591) (lf 13892968591)) (node (lf 135252682399894) (lf 9150593950447406153752) (lf 135252682399894) (lf 135252682399894)) (node (lf 68725987057693) (lf 1008923972597448790) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260681) (lf 93468420816916) (lf 3260681) (lf 3260681))) (node (node (lf 1677893641) (lf 1080977171206242382) (lf 1677893641) (lf 1677893641)) (node (lf 1564847) (lf 1080983764853276700) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 14965997604) (lf 7986798631) (lf 7986798631)) (node (lf 3195205) (lf 14764703780) (lf 3195205) (lf 3195205))) (node (node (lf 4362346525) (lf 7527082309176361648144) (lf 4362346525) (lf 4362346525)) (node (lf 129207314784459) (lf 7896107282434980642868) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723052) (lf 9395339272) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3252619) (lf 108863597101106) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 119857706909724) (lf 13355835527) (lf 13355835527)) (node (lf 133602945179827) (lf 7379517368183718068248) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106488855) (lf 8855446067257749012544) (lf 48934106488855) (lf 48934106488855)) (node (lf 1056891) (lf 7231970430594467725324) (lf 1056891) (lf 1056891))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665770) (lf 837768490630152220) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 122605478772744) (lf 1827035) (lf 1827035)) (node (lf 3473693) (lf 134150351650836) (lf 3473693) (lf 3473693))) (node (node (lf 3959644179) (lf 119859854671962) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 9150404811357684154414) (lf 1613893) (lf 1613893)) (node (lf 2040009) (lf 11946156082) (lf 2040009) (lf 2040009)) (node (lf 3359055) (lf 103359999082534) (lf 3359055) (lf 3359055))) (node (node (lf 303139) (lf 7379562399781945344016) (lf 303139) (lf 303139)) (node (lf 59929625468997) (lf 981883683135504436) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846332147) (lf 129749620129800) (lf 16846332147) (lf 16846332147)) (node (lf 3539327) (lf 9002893916859104002108) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13624254603) (lf 918829992434565166) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 8265006119719660945432) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882121) (lf 963880279742267464) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023647) (lf 7453376395475658784780) (lf 2023647) (lf 2023647))) (node (node (lf 29139004497941) (lf 1080969474624847936) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026781) (lf 900822184887795740) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 860280996711710732) (lf 942187) (lf 942187)) (node (lf 3260711) (lf 846774590507466788) (lf 3260711) (lf 3260711))) (node (node (lf 85835946946058649289785356) (lf 6715299469142098378768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 9150485876150976970798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 122608700555332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 103365502009386) (lf 3359067) (lf 3359067))) (node (node (lf 102816082649227) (lf 9150512881256066826256) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062962225558880396) (lf 8265042165009354391606) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13724936101522781798452) (lf 1062957271447273480) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 918823943845543952) (lf 8707854098070271393852) (lf 918823943845543952) (lf 918823943845543952))))) (node (node (node (node (lf 1204359) (lf 900809545872900120) (lf 1098986069003272260) (lf 1204359)) (node (lf 1351139265865875468) (lf 963853888912588824) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 16309215443) (lf 8265042167208377647162) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 846753699786424332) (lf 16577650871) (lf 16577650871))) (node (node (lf 112159850864772) (lf 1008913530995081268) (lf 112159850864772) (lf 112159850864772)) (node (lf 134153036538004) (lf 8265069170114444247064) (lf 134153036538004) (lf 134153036538004)) (node (lf 9224371956933029675162) (lf 1008918475039309900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248821441) (lf 9003074034455920082956) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282175639) (lf 963882483530252364) (lf 12282175639) (lf 12282175639)) (node (lf 105565801365684) (lf 927853678659469340) (lf 105565801365684) (lf 105565801365684)) (node (lf 7315693637) (lf 1099000914557960212) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 1062957271447273508) (lf 3391803) (lf 3391803))) (node (node (lf 1826977) (lf 1116971880478375952) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 7379535397975390371892) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 16376127604) (lf 7449731119) (lf 7449731119)) (node (lf 3285391) (lf 103366038880306) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 95668450738204) (lf 14093582418) (lf 2483200005)) (node (lf 1974417) (lf 6715425574329711493144) (lf 1974417) (lf 1974417)) (node (lf 16443285653) (lf 9150485886046581620800) (lf 16443285653) (lf 16443285653)) (node (lf 16846119099) (lf 93467883945996) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035172900632860393480) (lf 1116992774085738550) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362526745) (lf 1116976278794076184) (lf 4362526745) (lf 4362526745)) (node (lf 105181121531399715726917660) (lf 8855446081551400173658) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3408145) (lf 7231925398996240449556) (lf 3408145) (lf 3408145))) (node (node (lf 5972893705) (lf 1008923975214694486) (lf 5972893705) (lf 5972893705)) (node (lf 17248559293) (lf 1117015860944044060) (lf 17248559293) (lf 17248559293)) (node (lf 1892551) (lf 1564710) (lf 1892551) (lf 1892551)) (node (lf 3162439) (lf 120952453791780) (lf 3162439) (lf 3162439))) (node (node (lf 6509830169) (lf 8855247882485865283600) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478226456770) (lf 900818889842688052) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 202318730371180) (lf 81366276538376) (lf 202318730371180) (lf 202318730371180)) (node (lf 3219847) (lf 115460666966066) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 131952334995484) (lf 40133852274697) (lf 40133852274697)) (node (lf 133603213598867) (lf 8264961083723387158552) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215052822) (lf 1080969472007602240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974959) (lf 7748479264659274694668) (lf 974959) (lf 974959))) (node (node (lf 82814444134824463330082835) (lf 107214866972730) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916399648923) (lf 927840484519739420) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695256) (lf 122608700391432) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3408159) (lf 103358119854116) (lf 3408159) (lf 3408159))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 12550627475) (lf 12550627475)) (node (lf 11953940561512599404548) (lf 8264979110216524578862) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960523) (lf 882810542942093372) (lf 7449960523) (lf 7449960523)) (node (lf 3539279) (lf 1062957271447273510) (lf 3539279) (lf 3539279))) (node (node (lf 1400995) (lf 864770301614358544) (lf 1400995) (lf 1400995)) (node (lf 121509793849541) (lf 9150666023434607001652) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880243) (lf 882798990016725000) (lf 16577880243) (lf 16577880243)) (node (lf 878285499884830736) (lf 111063291478076) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 13624500363) (lf 963877534318641198) (lf 13624500363) (lf 13624500363)) (node (lf 7852236853) (lf 7527172385566955733016) (lf 7852236853) (lf 7852236853)) (node (lf 53332287234073) (lf 981894678251782216) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105473) (lf 9002902897670079692812) (lf 2105473) (lf 2105473))) (node (node (lf 10182836931262867980292) (lf 105564056027200) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860085) (lf 1116994970222805020) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 9396019212) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 11945787428) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663780156267462668) (lf 7526956208386795044880) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118210990497927) (lf 8265105211006091182126) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389533805) (lf 14966898758) (lf 8389533805) (lf 8389533805)) (node (lf 3178845) (lf 7305793452179133595690) (lf 3178845) (lf 3178845))) (node (node (lf 837765199679471754) (lf 8265123208911926280208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 9150503894947532996662) (lf 1695823) (lf 1695823)) (node (lf 16712114405) (lf 13556596744) (lf 16712114405) (lf 16712114405)) (node (lf 963877532305375248) (lf 108864805060676) (lf 963877532305375248) (lf 963877532305375248)))))) (node (node (node (node (node (lf 155653) (lf 89619862355984) (lf 909834882774548548) (lf 155653)) (node (lf 4093992997) (lf 9150666003643397701648) (lf 4093992997) (lf 4093992997)) (node (lf 1071978770998051014) (lf 9150593966940080570422) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 16375513096) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946296333) (lf 1116988376039227438) (lf 1946296333) (lf 1946296333)) (node (lf 64325524299813) (lf 9150485864056349065240) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 1080973870054113352) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 115458116829196) (lf 8658034801) (lf 8658034801))) (node (node (lf 99516071190661) (lf 963880284506996808) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738221977629) (lf 1008911876090232860) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 122605478903828) (lf 1990887) (lf 1990887)) (node (lf 3506479) (lf 1098976173398310948) (lf 3506479) (lf 3506479))) (node (node (lf 778273) (lf 8855121781696298680336) (lf 778273) (lf 778273)) (node (lf 8486466154191170060422) (lf 1008901982364893230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080994218402152652) (lf 14093639762) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3375457) (lf 108863060230186) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 963859940656201752) (lf 13288276038) (lf 1597579)) (node (lf 11745452175) (lf 83571205439512) (lf 11745452175) (lf 11745452175)) (node (lf 133605361344659) (lf 963872583160873018) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130805) (lf 76971719819276) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956875) (lf 837769597188259894) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 8855401009271242670104) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 981897976786665550) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227907) (lf 9932406804) (lf 3227907) (lf 3227907))) (node (node (lf 14429642887) (lf 1117004870861127756) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 1117004865827602460) (lf 532543) (lf 532543)) (node (lf 1941733) (lf 122608700391460) (lf 1941733) (lf 1941733)) (node (lf 3375425) (lf 108857557303332) (lf 3375425) (lf 3375425))) (node (node (lf 1564823) (lf 8264925050528321617936) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 7896071253637961613364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 134155384815704) (lf 16040943791) (lf 16040943791)) (node (lf 3482023) (lf 7305793456577180106802) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 102265520603164) (lf 15838576728) (lf 13221666949)) (node (lf 32439150206995) (lf 7896017195049270280216) (lf 32439150206995) (lf 32439150206995)) (node (lf 1098999269451923604) (lf 8265060184905422045248) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727329235005) (lf 6936777489418304241676) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731956877) (lf 878307492936286266) (lf 9731956877) (lf 9731956877)) (node (lf 8120606745) (lf 918829986595848220) (lf 8120606745) (lf 8120606745)) (node (lf 15101305037) (lf 1117012562677792858) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 7305757411287486660628) (lf 3178773) (lf 3178773))) (node (node (lf 10268885140) (lf 1117010368419266646) (lf 10268885140) (lf 10268885140)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 1892553) (lf 105014769680426) (lf 1892553) (lf 1892553)) (node (lf 3375433) (lf 1099008059235991588) (lf 3375433) (lf 3375433))) (node (node (lf 12953329817) (lf 7896026197850478526480) (lf 12953329817) (lf 12953329817)) (node (lf 1679437) (lf 918833288352202804) (lf 1679437) (lf 1679437)) (node (lf 1990771) (lf 1062930883167813640) (lf 1990771) (lf 1990771)) (node (lf 3473789) (lf 9003074055346641010738) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9740205143287027277828) (lf 810743601377476654) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8929061901273685835922) (lf 7379535382582227583000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 9150503904843137646664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105583) (lf 7453367388276404027404) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 927847087293972544) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 98964368424988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958095008) (lf 115461539381256) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195173) (lf 846770192460890148) (lf 3195173) (lf 3195173))) (node (node (lf 981886983751221386) (lf 131952335093872) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13758931077) (lf 8265006131814288850990) (lf 13758931077) (lf 13758931077)) (node (lf 15906726091) (lf 1098983325056270396) (lf 15906726091) (lf 15906726091)) (node (lf 3342675) (lf 15838576678) (lf 3342675) (lf 3342675))) (node (node (lf 10846928735012479320070) (lf 8855337954478412857360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886871693) (lf 7379562420672666271798) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 882808885621522440) (lf 2007157) (lf 2007157)) (node (lf 819744752043212816) (lf 120958896275516) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 77978150488493595035746308) (lf 783715955561054232) (lf 13154058308) (lf 77978150488493595035746308)) (node (lf 7315365931) (lf 810731499300290584) (lf 7315365931) (lf 7315365931)) (node (lf 8781650092016033906830) (lf 1116992771468492854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791))) (node (node (lf 112709673787531) (lf 878307492533633076) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702859460787) (lf 8043699234030272217112) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357961242) (lf 9150548943038434689100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969217) (lf 134149814779916) (lf 8657969217) (lf 8657969217))) (node (node (lf 810731505810817156) (lf 1080973869248479267) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723839311901) (lf 927851479636181020) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1004410478975811604) (lf 1925315) (lf 1925315)) (node (lf 3309875) (lf 990895278289027108) (lf 3309875) (lf 3309875))) (node (node (lf 516111) (lf 810727101253779472) (lf 516111) (lf 516111)) (node (lf 40136939708425) (lf 7084369478396991160372) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307833233612) (lf 1826904) (lf 130307833233612) (lf 130307833233612)) (node (lf 3490145) (lf 120957688315946) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 1008913529116033048) (lf 1062958370959065158) (lf 872488965)) (node (lf 1433745) (lf 7379481339386699038744) (lf 1433745) (lf 1433745)) (node (lf 14832787605) (lf 1116994970491748410) (lf 14832787605) (lf 14832787605)) (node (lf 8389615707) (lf 846753699786440716) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706443) (lf 918841538581725238) (lf 13892706443) (lf 13892706443)) (node (lf 104465887019158) (lf 8855419023669752184856) (lf 104465887019158) (lf 104465887019158)) (node (lf 68725718605853) (lf 981902374833176662) (lf 68725718605853) (lf 68725718605853)) (node (lf 3350935) (lf 9932423188) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 981897979403911246) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 1117010363385823260) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 1826852) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 945866977925742628) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 6862999522521609830416) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 864790092823658548) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855513644349823500462) (lf 765688905285599240) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277173) (lf 8707746006181656166450) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4764803079) (lf 112163272884252) (lf 134156257230956) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 9150395792063801491480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254355) (lf 9150512907644345892928) (lf 65426915254355) (lf 65426915254355)) (node (lf 114852675792889672121417788) (lf 801717705391882252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1543675923) (lf 963877535123947578) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1116988373152940060) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 1117024657305698416) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 107762072190996) (lf 3424537) (lf 3424537))) (node (node (lf 1946378259) (lf 1080983768276009050) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 810743598760230958) (lf 1630403) (lf 1630403)) (node (lf 16712081609) (lf 882810542271004722) (lf 16712081609) (lf 16712081609)) (node (lf 3244363) (lf 11945787430) (lf 3244363) (lf 3244363))) (node (node (lf 15101075617) (lf 819734305340571664) (lf 15101075617) (lf 15101075617)) (node (lf 59929625469003) (lf 8265123228703135580212) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 108856349065224) (lf 7852679219) (lf 7852679219)) (node (lf 3383707) (lf 7748515319844572790844) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597722763) (lf 864786796906020910) (lf 9597722763) (lf 9597722763)) (node (lf 3557187605) (lf 7600923333064909127704) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348809) (lf 8265105225299742343240) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056431) (lf 8117450174931155845132) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 981891934036115520) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 1080963973643681820) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 134155384815624) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 93464394285092) (lf 3326245) (lf 3326245))) (node (node (lf 51129237020685) (lf 684626310076760080) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834057990151) (lf 8043681231726390607918) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 13154115652) (lf 16846250187) (lf 16846250187)) (node (lf 3178841) (lf 9002812842170206535722) (lf 3178841) (lf 3178841))) (node (node (lf 3959808043) (lf 8265060158517142978576) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629901) (lf 8855301946572114755638) (lf 130306960629901) (lf 130306960629901)) (node (lf 13724936103172250681444) (lf 1062952873400696840) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 878307490117713936) (lf 990895278289256508) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1335429) (lf 878301993096364056) (lf 945863679793578052) (lf 1335429)) (node (lf 7315169293) (lf 900803493189877784) (lf 7315169293) (lf 7315169293)) (node (lf 12470512451469747699730) (lf 9150449853951027707962) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 8707529812508821061644) (lf 16577880247) (lf 16577880247))) (node (node (lf 918813498284261508) (lf 981883685752750132) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134153036538034) (lf 918817895189413912) (lf 134153036538034) (lf 134153036538034)) (node (lf 120410684874907) (lf 981896877275037772) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 1062926485121859596) (lf 17249018049) (lf 17249018049))) (node (node (lf 5838921751) (lf 1117002671837872200) (lf 5838921751) (lf 5838921751)) (node (lf 8389107741) (lf 1080973869248479260) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 14966489108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277113) (lf 13153894436) (lf 3277113) (lf 3277113))) (node (node (lf 1319063) (lf 918813493921284112) (lf 1319063) (lf 1319063)) (node (lf 1477229061188648968) (lf 8855256909476329340980) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7584210991) (lf 15839256684) (lf 7584210991) (lf 7584210991)) (node (lf 3309923) (lf 9002956957358282653738) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409392645) (lf 1116999920173121560) (lf 134153975529546) (lf 1409392645)) (node (lf 16174669969) (lf 8855220865286147522584) (lf 16174669969) (lf 16174669969)) (node (lf 16443482309) (lf 8043681241621995257920) (lf 16443482309) (lf 16443482309)) (node (lf 16846315707) (lf 6936741460621285212172) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 1008913531129298998) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362526773) (lf 1008889887736987672) (lf 4362526773) (lf 4362526773)) (node (lf 68725718491165) (lf 9150666042126304673878) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293449) (lf 7748398204264028389396) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 1117005970372755534) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 1117012562409111580) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 129757338239012) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 15838576676) (lf 3260741) (lf 3260741))) (node (node (lf 6509830173) (lf 7896017190651223769104) (lf 6509830173) (lf 6509830173)) (node (lf 120410282221707) (lf 8043681235024925491252) (lf 120410282221707) (lf 120410282221707)) (node (lf 202317723713644) (lf 76971719622664) (lf 202317723713644) (lf 202317723713644)) (node (lf 3424633) (lf 7748524321546269409330) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13355901063) (lf 119859854393372) (lf 13355901063) (lf 13355901063)) (node (lf 102816485367955) (lf 7527091320773662916632) (lf 102816485367955) (lf 102816485367955)) (node (lf 65426915254295) (lf 9150593972437638709312) (lf 65426915254295) (lf 65426915254295)) (node (lf 1056879) (lf 7305757406889440149516) (lf 1056879) (lf 1056879))) (node (node (lf 3422773267) (lf 1080966176089964602) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 864790088797028380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 14965571592) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 1062930883168370708) (lf 3490077) (lf 3490077))) (node (node (lf 6107127827) (lf 1080987066810892384) (lf 6107127827) (lf 6107127827)) (node (lf 11953832472922519257092) (lf 819750798014988334) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117024664420122824) (lf 122607492595762) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3408207) (lf 990895278289027110) (lf 3408207) (lf 3408207))) (node (node (lf 319523) (lf 7527136352371890192400) (lf 319523) (lf 319523)) (node (lf 51132458639373) (lf 8855446060660679245876) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662547) (lf 134148203511816) (lf 16443662547) (lf 16443662547)) (node (lf 89619861889040) (lf 7453376421863937851452) (lf 89619861889040) (lf 89619861889040)))) (node (node (node (lf 11476787339) (lf 918841538044854318) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 8855301930079440338968) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106505241) (lf 8265123239698251857992) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023615) (lf 108861046964236) (lf 2023615) (lf 2023615))) (node (node (lf 29139004465157) (lf 1080971125838446656) (lf 29139004465157) (lf 29139004465157)) (node (lf 68723839311931) (lf 918836583665713180) (lf 68723839311931) (lf 68723839311931)) (node (lf 876579) (lf 860290892316508172) (lf 876579) (lf 876579)) (node (lf 3309863) (lf 882803388063301668) (lf 3309863) (lf 3309863))) (node (node (lf 85837127537679366701088780) (lf 6862873421732043227152) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393167559) (lf 900815591307804718) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 1062957277017636932) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 846770194340085802) (lf 3391835) (lf 3391835))) (node (node (lf 129205167055019) (lf 8265105194513416765456) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472097464460) (lf 8855337975369133785142) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724936103172250566708) (lf 1098986069003108360) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 918841536031588368) (lf 9003002003250161090620) (lf 918841536031588368) (lf 918841536031588368))))) (node (node (node (node (lf 1335431) (lf 900827138058944536) (lf 8707854102468317904964) (lf 1335431)) (node (lf 1433647) (lf 981868287690506264) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8855337977568157040698) (lf 14430134419) (lf 14430134419)) (node (lf 9150697582724241866934) (lf 882782497342259212) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 1080962877555081268) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 8855364980474223640600) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 9150666036628746534988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1157561459784024256) (lf 765693303332306964) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14429659287) (lf 981896882039767116) (lf 14429659287) (lf 14429659287)) (node (lf 12886450362) (lf 963882476215304220) (lf 12886450362) (lf 12886450362)) (node (lf 7315693605) (lf 14965588004) (lf 7315693605) (lf 7315693605)) (node (lf 3473723) (lf 1098986069003108388) (lf 3473723) (lf 3473723))) (node (node (lf 1269911) (lf 79173158928400) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 837768495059386420) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 16375513183) (lf 16175194347) (lf 16175194347)) (node (lf 3375473) (lf 846774592386596914) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630683653) (lf 98966985670684) (lf 120960372670546) (lf 4630683653)) (node (lf 16174817425) (lf 7084360455804573614104) (lf 16174817425) (lf 16174817425)) (node (lf 134155184259268) (lf 900825486912454720) (lf 134155184259268) (lf 134155184259268)) (node (lf 1130536563082215610) (lf 7748398199865981878284) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1224988445433233416) (lf 1116999922186387510) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120705079) (lf 810743593928343580) (lf 8120705079) (lf 8120705079)) (node (lf 12839492372788972978204) (lf 9150593986731289870426) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3457297) (lf 7305712375291212873748) (lf 3457297) (lf 3457297))) (node (node (lf 84628054144109948558278664) (lf 1008923977362178134) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 17248559265) (lf 123153624596508) (lf 17248559265) (lf 17248559265)) (node (lf 16040911047) (lf 1826854) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 129749620555812) (lf 3211591) (lf 3211591))) (node (node (lf 4362346513) (lf 9150395787665754980368) (lf 4362346513) (lf 4362346513)) (node (lf 8043708269824413548682) (lf 8043699249423435006004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194349) (lf 765693303332175880) (lf 16175194349) (lf 16175194349)) (node (lf 3375485) (lf 11946098738) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9739988966106397196292) (lf 136350381572124) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6863008549520194945170) (lf 8855256894083166552088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 1116998269026631744) (lf 135804116164807) (lf 135804116164807)) (node (lf 909407) (lf 846753701665669132) (lf 909407) (lf 909407))) (node (node (lf 10134659219) (lf 900825489529700416) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 981883680853491740) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095537184) (lf 122608834625544) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3473695) (lf 311332) (lf 3473695) (lf 3473695))) (node (node (lf 14698111123) (lf 123156242071648) (lf 14698111123) (lf 14698111123)) (node (lf 13758963909) (lf 8855274920576303972398) (lf 13758963909) (lf 13758963909)) (node (lf 8255266891) (lf 891816085010505788) (lf 8255266891) (lf 8255266891)) (node (lf 3162451) (lf 13288128550) (lf 3162451) (lf 3162451))) (node (node (lf 1466531) (lf 7527172381168909221904) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 1080962874937835572) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846315731) (lf 11408850952) (lf 16846315731) (lf 16846315731)) (node (lf 89619861569552) (lf 7748542341442337062972) (lf 89619861569552) (lf 89619861569552)))) (node (node (node (lf 7453250302387237781643) (lf 981880387217866798) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557072917) (lf 7600959361861928157208) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769369) (lf 8855446071655795523656) (lf 66526963769369) (lf 66526963769369)) (node (lf 8658067577) (lf 111060070252556) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182836931263069331460) (lf 107215269625920) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4094124061) (lf 102262903357468) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 14966423564) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 945853783786012708) (lf 3457325) (lf 3457325))) (node (node (lf 85837127663781805736230924) (lf 7600743184681767469072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 9150548926545760272430) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584194637) (lf 122608834773062) (lf 7584194637) (lf 7584194637)) (node (lf 3244381) (lf 107763548586026) (lf 3244381) (lf 3244381))) (node (node (lf 1053944579064422562) (lf 981863891926204432) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 43435743043599) (lf 9150512902146787754038) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114357) (lf 14093533192) (lf 16712114357) (lf 16712114357)) (node (lf 981874338628845584) (lf 891820484265033796) (lf 981874338628845584) (lf 981874338628845584)))))) (node (node (node (node (node (lf 286725) (lf 107212048400400) (lf 8117477227315245695044) (lf 286725)) (node (lf 2885984269) (lf 1080943083728535568) (lf 2885984269) (lf 2885984269)) (node (lf 999912930287337614) (lf 1008906380411404342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147447) (lf 129749620555784) (lf 8121147447) (lf 8121147447))) (node (node (lf 42333143965709) (lf 1116999921649516590) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299797) (lf 900803496679899160) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 1117002667073142856) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034785) (lf 9395961868) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268876933) (lf 981894683016511560) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311925) (lf 1116998268757737500) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892547) (lf 122605478920212) (lf 1892547) (lf 1892547)) (node (lf 3522863) (lf 882808885621522468) (lf 3522863) (lf 3522863))) (node (node (lf 221199) (lf 9150269686876188377104) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 9150666020136072118318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957302051044) (lf 14966997074) (lf 131957302051044) (lf 131957302051044)) (node (lf 3408225) (lf 8707755008982864412714) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 963877532842246168) (lf 120959567364166) (lf 1335443)) (node (lf 16040452267) (lf 6641611576436974796824) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 8855446063959214129210) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 990868890009763852) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956871) (lf 864791194952532022) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 9150548914451132366872) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 1008919574550937678) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 945837291111481364) (lf 3285391) (lf 3285391))) (node (node (lf 14429905047) (lf 112161125793868) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 112158508154908) (lf 516155) (lf 516155)) (node (lf 2007269) (lf 122608834625572) (lf 2007269) (lf 2007269)) (node (lf 3408193) (lf 1062958370958917668) (lf 3408193) (lf 3408193))) (node (node (lf 1826967) (lf 8855220860888101011472) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 8265006135112823734324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 1099008066416705644) (lf 16040911055) (lf 16040911055)) (node (lf 3506545) (lf 7453367409167124955186) (lf 3506545) (lf 3506545)))) (node (node (node (lf 107762072780933) (lf 105564055535644) (lf 16375513176) (lf 107762072780933)) (node (lf 63225878470707) (lf 8043591147639215128600) (lf 63225878470707) (lf 63225878470707)) (node (lf 134155184144532) (lf 8855355995265201438784) (lf 134155184144532) (lf 134155184144532)) (node (lf 68726792364093) (lf 7231925394598193938444) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805715085) (lf 900827140340645946) (lf 10805715085) (lf 10805715085)) (node (lf 8120705049) (lf 963865983540641820) (lf 8120705049) (lf 8120705049)) (node (lf 123160135155916) (lf 9150666047623862812768) (lf 123160135155916) (lf 123160135155916)) (node (lf 3277077) (lf 103364025614356) (lf 3277077) (lf 3277077))) (node (node (lf 10738671766) (lf 117660831416406) (lf 10738671766) (lf 10738671766)) (node (lf 614467) (lf 7379508373079091216430) (lf 614467) (lf 614467)) (node (lf 1974501) (lf 1098983323848310826) (lf 1974501) (lf 1974501)) (node (lf 3424585) (lf 801734195516096550) (lf 3424585) (lf 3424585))) (node (node (lf 15100813465) (lf 8264961079325340647440) (lf 15100813465) (lf 15100813465)) (node (lf 51132458688581) (lf 9150512901047276126260) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986913395) (lf 93461307228168) (lf 7986913395) (lf 7986913395)) (node (lf 3506557) (lf 7305793462074738245692) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1138699) (lf 819750800632234030) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 837753101896597528) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 918844283468480584) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105567) (lf 107761535320076) (lf 2105567) (lf 2105567))) (node (node (lf 12013756563) (lf 927848738507571264) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 864791188308672540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 122609640030216) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 882798990016725028) (lf 3227941) (lf 3227941))) (node (node (lf 33537051025421) (lf 131954482577520) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 9150449847353957941294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726059) (lf 1099000917242314812) (lf 15906726059) (lf 15906726059)) (node (lf 3359063) (lf 16375513126) (lf 3359063) (lf 3359063))) (node (node (lf 10847144907794593103878) (lf 9150485859658302554128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306960629957) (lf 7527136373262611120182) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329415221) (lf 12616957960) (lf 68727329415221) (lf 68727329415221)) (node (lf 878301992559493136) (lf 129754989428796) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1106053) (lf 878297595049787416) (lf 120959433146436) (lf 1106053)) (node (lf 7315218445) (lf 819738698689249304) (lf 7315218445) (lf 7315218445)) (node (lf 1728595) (lf 7379562422871689527354) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 81373255860236) (lf 16712130775) (lf 16712130775))) (node (node (lf 112709673787525) (lf 900827139937992756) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573461) (lf 8265060162915189489688) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 963882478765523020) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657838145) (lf 8707809035685718540300) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237015) (lf 1080973872671359048) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 963880277192015900) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 1004411578487455764) (lf 1925283) (lf 1925283)) (node (lf 3326259) (lf 1062952873400696868) (lf 3326259) (lf 3326259))) (node (node (lf 778255) (lf 837748699420655632) (lf 778255) (lf 778255)) (node (lf 48933166964745) (lf 7379517383576880857140) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957302001868) (lf 14765514844) (lf 131957302001868) (lf 131957302001868)) (node (lf 3514795) (lf 129753781469226) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 1080953530968047640) (lf 13556711498) (lf 1409359877)) (node (lf 1974447) (lf 7600842268271616311320) (lf 1974447) (lf 1974447)) (node (lf 16443400389) (lf 7527172407557188288576) (lf 16443400389) (lf 16443400389)) (node (lf 8389615675) (lf 9395552268) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222791) (lf 963870386754863158) (lf 11745222791) (lf 11745222791)) (node (lf 135252682399922) (lf 981868289972715544) (lf 135252682399922) (lf 135252682399922)) (node (lf 68725987057741) (lf 8855446079352376918102) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178761) (lf 7231889370199221420052) (lf 3178761) (lf 3178761))) (node (node (lf 1677910025) (lf 1008919577168183374) (lf 1677910025) (lf 1677910025)) (node (lf 1564859) (lf 117656066375708) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 122609640030244) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 14093533220) (lf 3547567) (lf 3547567))) (node (node (lf 2214830105) (lf 7084360451406527102992) (lf 2214830105) (lf 2214830105)) (node (lf 129206509478091) (lf 7527172400960118521908) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 846753699786227720) (lf 1974385) (lf 1974385)) (node (lf 3309941) (lf 9002893911361545863218) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2617434119) (lf 113260637044764) (lf 1062970465587003480) (lf 2617434119)) (node (lf 102816619602099) (lf 810731504132325400) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587159) (lf 8265105220901695832128) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852565098911132447113276) (lf 8707664920497642422284) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1812111379) (lf 981886984287633466) (lf 1812111379) (lf 1812111379)) (node (lf 33539064487979) (lf 95665833492508) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1564767) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 9932832788) (lf 3375389) (lf 3375389))) (node (node (lf 3959660571) (lf 1117012567442522202) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 2040049) (lf 1004410480989077554) (lf 2040049) (lf 2040049)) (node (lf 3260747) (lf 891816085010481190) (lf 3260747) (lf 3260747))) (node (node (lf 1008911880453030032) (lf 8264979093723850162192) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 51132458688525) (lf 8855419039062914973748) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 294920) (lf 7718199347) (lf 7718199347)) (node (lf 3408255) (lf 882808886963765308) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10403029131) (lf 878307492130979886) (lf 10403029131) (lf 10403029131)) (node (lf 7852171315) (lf 7896071238244798824472) (lf 7852171315) (lf 7852171315)) (node (lf 66526963769431) (lf 8855401035659521736776) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056383) (lf 8707745985290935238668) (lf 2056383) (lf 2056383))) (node (node (lf 15944596496403) (lf 1008911880586788928) (lf 15944596496403) (lf 15944596496403)) (node (lf 35738222026805) (lf 1116992771199516700) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 860268902083624972) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 990885382684229668) (lf 3162407) (lf 3162407))) (node (node (lf 51131384569877) (lf 6420151563962208682000) (lf 51131384569877) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 8265042160611307880494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250155) (lf 14966882372) (lf 16846250155) (lf 16846250155)) (node (lf 3211609) (lf 7231970447087142141994) (lf 3211609) (lf 3211609))) (node (node (lf 32438747488267) (lf 9150503874056812068880) (lf 32438747488267) (lf 32438747488267)) (node (lf 1062970472097464516) (lf 9150449851752004452406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13724936103172250681396) (lf 13153894408) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 900809545336029200) (lf 1062952873400926268) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 1597573) (lf 864780748853870616) (lf 8707809066472044118084) (lf 1597573)) (node (lf 7315365901) (lf 918817891967795224) (lf 7315365901) (lf 7315365901)) (node (lf 12470512453668770955282) (lf 864793391358541882) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 765688905285795852) (lf 16577781975) (lf 16577781975))) (node (node (lf 112159850864778) (lf 981891933230809140) (lf 112159850864778) (lf 112159850864778)) (node (lf 134152566751380) (lf 7896134288639582126104) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029675210) (lf 8855446073854818779212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248952545) (lf 1098955282677694476) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268893331) (lf 109964250021960) (lf 10268893331) (lf 10268893331)) (node (lf 106115557187765) (lf 1117002666804314140) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 122605479329812) (lf 1876069) (lf 1876069)) (node (lf 3309881) (lf 945863679390810148) (lf 3309881) (lf 3309881))) (node (node (lf 1319055) (lf 981863889643995152) (lf 1319055) (lf 1319055)) (node (lf 13490512069) (lf 9150404814656219037748) (lf 13490512069) (lf 13490512069)) (node (lf 7449960527) (lf 15838576735) (lf 7449960527) (lf 7449960527)) (node (lf 3342691) (lf 1062942977796276266) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483134469) (lf 89620399226904) (lf 8707809069770579001418) (lf 2483134469)) (node (lf 1581201) (lf 9150368770466037219352) (lf 1581201) (lf 1581201)) (node (lf 14832672917) (lf 8265042170506912530496) (lf 14832672917) (lf 14832672917)) (node (lf 16846250203) (lf 7231889365801174908940) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 1080963977066709046) (lf 1187857) (lf 1187857)) (node (lf 3691421721) (lf 9150666008041444212760) (lf 3691421721) (lf 3691421721)) (node (lf 12839492374438441861196) (lf 1080981566635507798) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3326217) (lf 765693306419363860) (lf 3326217) (lf 3326217))) (node (node (lf 5972893717) (lf 113260637421646) (lf 5972893717) (lf 5972893717)) (node (lf 11806492703664705601568) (lf 119855089664028) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1958119) (lf 134155384815652) (lf 1958119) (lf 1958119)) (node (lf 3293509) (lf 16375513124) (lf 3293509) (lf 3293509))) (node (node (lf 2214797329) (lf 8043591143241168617488) (lf 2214797329) (lf 2214797329)) (node (lf 129206509461643) (lf 8265042163909842763828) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723052) (lf 1062926485121237000) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3449251) (lf 9002902918560800620594) (lf 3449251) (lf 3449251)))) (node (node (node (lf 108861718642823) (lf 123156241842204) (lf 108861718642823) (lf 108861718642823)) (node (lf 133603213615283) (lf 7600878297068635340824) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426781003799) (lf 1008911877969543232) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056863) (lf 7453331359479384997900) (lf 1056863) (lf 1056863))) (node (node (lf 5570256915) (lf 1116999922454822970) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 900818886352863260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 14965587976) (lf 1827023) (lf 1827023)) (node (lf 3522845) (lf 93461307244580) (lf 3522845) (lf 3522845))) (node (node (lf 3959644171) (lf 1080987068958376032) (lf 3959644171) (lf 3959644171)) (node (lf 97926681079912863791333380) (lf 7084387489496965791790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 1098983324385181746) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 1062952873400696870) (lf 3457359) (lf 3457359))) (node (node (lf 352291) (lf 8265006115321614434320) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 9150593965840568942644) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 311304) (lf 16443662515) (lf 16443662515)) (node (lf 10939293724) (lf 108864268189756) (lf 10939293724) (lf 10939293724)))) (node (node (node (lf 11476885643) (lf 927837191689322542) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 9150449835259330035736) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882073) (lf 8855419050058031251528) (lf 66526426882073) (lf 66526426882073)) (node (lf 1958079) (lf 891789697939456012) (lf 1958079) (lf 1958079))) (node (node (lf 10182836931263069331474) (lf 1116998271643877440) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094124085) (lf 963872580610506780) (lf 4094124085) (lf 4094124085)) (node (lf 106994141370981130044981282) (lf 882810539720867852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 891810587452260388) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663781805736280084) (lf 7084234350616960499728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486189767) (lf 8265060175009817395246) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389501035) (lf 1098986074036666436) (lf 8389501035) (lf 8389501035)) (node (lf 3490139) (lf 8117414162626811232298) (lf 3490139) (lf 3490139))) (node (node (lf 129204361715851) (lf 9150548910053085855760) (lf 129204361715851) (lf 129204361715851)) (node (lf 8707854107422429315212) (lf 9150485880549023481910) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712114419) (lf 13288128520) (lf 16712114419) (lf 16712114419)) (node (lf 927831143100301328) (lf 9003074060844199149628) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 1597575) (lf 918823944382414872) (lf 9003074065242245660740) (lf 1597575)) (node (lf 61026049810471) (lf 1008889885857382424) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309248211) (lf 9150485882748046737466) (lf 16309248211) (lf 16309248211)) (node (lf 2039929) (lf 891789696731217932) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 1080971125033140276) (lf 3154255887) (lf 3154255887)) (node (lf 3691405351) (lf 9150512885654113337368) (lf 3691405351) (lf 3691405351)) (node (lf 9224371956382669815962) (lf 1117004866096398412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 801722100888141844) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 1008918479804039244) (lf 12282159251) (lf 12282159251)) (node (lf 12685099188) (lf 981896874993221660) (lf 12685099188) (lf 12685099188)) (node (lf 7852564549) (lf 122606955348004) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 909835981346619428) (lf 3506491) (lf 3506491))) (node (node (lf 1269903) (lf 6641611572038928285712) (lf 1269903) (lf 1269903)) (node (lf 58829174317131) (lf 7379562419573154644020) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194343) (lf 16376389748) (lf 16175194343) (lf 16175194343)) (node (lf 3408241) (lf 8117414167024857743410) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 107214463729692) (lf 129756465823826) (lf 4630814725)) (node (lf 131954281660560) (lf 7379508360984463310872) (lf 131954281660560) (lf 131954281660560)) (node (lf 120960373522580) (lf 7600977398250670227520) (lf 120960373522580) (lf 120960373522580)) (node (lf 68727732084829) (lf 765688908372852748) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1224996691971784716) (lf 100066497888310) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8120623129) (lf 837765192095219740) (lf 8120623129) (lf 8120623129)) (node (lf 15101305051) (lf 1008926171620704346) (lf 15101305051) (lf 15101305051)) (node (lf 3490065) (lf 97866467393556) (lf 3490065) (lf 3490065))) (node (node (lf 87971199107220) (lf 1080981569252753494) (lf 87971199107220) (lf 87971199107220)) (node (lf 1153027620231151776) (lf 1117024657037197340) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 860285396771553322) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 134148203937828) (lf 3260743) (lf 3260743))) (node (node (lf 6509830161) (lf 810727106085814288) (lf 6509830161) (lf 6509830161)) (node (lf 8634004080183119200394) (lf 8265060178308352278580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974511) (lf 846758097832804360) (lf 1974511) (lf 1974511)) (node (lf 3391869) (lf 129754318340146) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740205138888510980100) (lf 136352529055772) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929061901273753084066) (lf 9150404799263056248856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 7600977402648716738632) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 8707709956493916209164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10403094675) (lf 900827140743299136) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 1008905279020367900) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 1564680) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490079) (lf 5905891364) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 123158389555296) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 9150422825756193669166) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181262891) (lf 12819333180) (lf 7181262891) (lf 7181262891)) (node (lf 3227987) (lf 14093533222) (lf 3227987) (lf 3227987))) (node (node (lf 10773348927598900822020) (lf 7896107262643771342864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713566560397) (lf 1116991671956865076) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315699) (lf 93464394285064) (lf 16846315699) (lf 16846315699)) (node (lf 783715955024183312) (lf 9002920938456868274236) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1155085) (lf 1008901984982138926) (lf 1155085) (lf 1155085)) (node (lf 7852171301) (lf 7896107267041817853976) (lf 7852171301) (lf 7852171301)) (node (lf 66526426767385) (lf 9150593976835685220424) (lf 66526426767385) (lf 66526426767385)) (node (lf 8658067569) (lf 7748542315054057996300) (lf 8658067569) (lf 8658067569))) (node (node (lf 99516071190675) (lf 918844288233209928) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107771) (lf 900825483422728220) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 945860934504169484) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 97862440861732) (lf 3359023) (lf 3359023))) (node (node (lf 270363) (lf 7895891089861657165840) (lf 270363) (lf 270363)) (node (lf 8486466157489772093634) (lf 8265123225404600696878) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389501029) (lf 13557555274) (lf 8389501029) (lf 8389501029)) (node (lf 3277149) (lf 7748515309948968140842) (lf 3277149) (lf 3277149))) (node (node (lf 1053937981793255562) (lf 8855446040869469945872) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920488879339945998) (lf 8265105215404137693238) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443547829) (lf 720904) (lf 16443547829) (lf 16443547829)) (node (lf 1008895936393117712) (lf 8707755023276515573828) (lf 1008895936393117712) (lf 1008895936393117712)))))))
set_option maxRecDepth 524288 in
private def p28222 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64636f81908db31b740c846c38dc20642355c6d90321036e36180da801b1aac00646a98d520032352c6a500191a7e34f800c8da306d426484df0f0e1f04368814f02ee1efc317864b0f0a1f3438c827705a90b4619382d085ab0c9c16a42d7864e0b5a246c4cb09191166266845888b7133422d4401899e10021d2c34707490ea61a383a887470d1c1d144178692105a26ec4c909b9136e26484da89d7134427544e789a2139a87ac4d521e943fe0ed90fea23706fc86f43bd869e0ef2869c5e121a5426e193909aa1230d1484850978696425a839c34b20e542be26990aea0d30cbc8344229866608a2206c4d7081907ee0ed81fa83ff076c0ff41fd83b607f21b3c34b06cd125e269849687870d3c1e143bb869e0eea203c4d7080d101626b84048817135c20542af86620aba159c33105650bae19782ea85cb0cbc17242e3865e0b8a100c1db040109760ee825c84c30774130442786a2109a1c2c34d070911ae26a846a88d31354234446789aa119a156c33105590ac619882b084cb0774132425f83ba097a131c1dd04c5080e0ed8202870f0d341c34383869a0e0a1bfc34d06fd0e061a68380877f0d3c1df43c1869e0f02231c4d508c5119626a8464867f0cb419f50578b42415a24fc4d3093d126e269849a8933134c24c449d89a61272272c4d109c9138e26884e289d313442744e8183b63a0283fc4d520fd42560ee9094a10b0cc484251198a4e1802366c7b70d991b6e36d8190a22f14143005113a22617c288ac5f106b2444e39b87aea2230344881510f898a2f5a886c6c90f5d442e05780ab00550d661a18358a2130cc4308811b0561441e0a78176a20306d43c881770daf1cbc36b459f838244020bac085216e05d2270c4c909c116762cf859d0a294416198811b05591ed63db87b4a2070d0c01e80f921da0d62628c3510696110a611cc5105e6308a880c4c90d1e13748518beea1ff0d3c2b88514a1fb010483842e7865e0b9a273c1c709cd43ee132802b03e6057c174424b83b2092a35ac7830d6943e60e181468e9316e437fc7490dfd3a0e04f822285d30cbc1744e818ae201ec1004e6d8cfa17a43254e658b52169428a44838896120a275c69709d5384e4ee8085161531b623f8c6c972f11dc238847518fd297e09d81331c2529365268a5f1cda0f2474c4a5f949a297c1e38e6e94bf0f34526ce831d020f4c7324a3b94be28ec5268b8d058e2e5a526c2bb057e2eaa51dca5f149a28ec15e8a3ca1ef19fc32550f5823a119a80ec3cf07964072879c03906b7146c1ad47378f061cda878c193033a051a364c7830d9143be2e185bf0cf1424e2958600a1070d0c1ea816d2106424c876c7390d971c8c36550eb8a06141431e50e9865a1a6c0e6833ea1cf1a6c27450e58b2a0cac04f8220a1c71efc3e0879e866f1a0419281c106160cda870c5950af616da86fc4c90d16137a86ec5cd01a203e412587090d89436e1a684d709aa0e1a86bc69b21ad1c263dc8708a1b315ec2be8c9aa1af13440e684eaa1ab02a406441498292404428f904c8293146428d9012828b05140ca8148a1a703a421350d18d621cca867c03306ad433680683d32085432e80683d71d0d0ef603983bca1931c94863c7cd0dfd43160cc81a90191430e3c390c18f821b4285fc1c5217b04740a350bb8d1613242c984010b7242ce3a48752813715a42d64097812e004404d5033a06640448599000a06740cc1e583c91d1540ce81983d71cf942e66f78e03079237ea85bc187017d42d60a8848ea1670f441e48e66a16316542dc440989ae02cc20450af8c66107c24d50ad9bde380c1eb8db2a15742ac80883d51d1542ae1e983d91ccd42a6744904907ae403a853c525214b15942c450a38e561e363c7878ca143010406e802aa13f046c84ec1c5028d426e318815905a9426619786390b3a19e284bc04506cd42562f080e904c1424e13b80d101f5424629a805106e5423e02f908d8dca1ac63dd86b0a1170d0c1ad5089838a050a3ccc7b30f31421e14286430be5421630d81270561420e28f803d06b5420606980faa0ff186c0938466a0fb06d40c884dd0db21f343c2507b8692172c0698416a0f31ba4363c79b0d8d41de0c887750f821b6a83ac6250c4e19e2839c04306cd41c60388090a0df1344275506d869e15c403d83bea0d318e41724007800e0014834506b821a008406e80c70121037606f80dd035510262d584089f3707741478f9aa0d317341255067823604fa37bc4d708111ab635686f68e831e0c3a047498f9a1e7239dc7b90e911a86350873a8ec30fac79a46f98f721be2351c6a30e951cf638882c88d4f1a9c3b0470b8d4e1c2a351c6a30e7941963a687b30ebd418e33f85b88de31eec3785061806200b60168e208ddf1ee4377505f8f161af63d286bc8b1f0484092802a8b17163c27d858aa0bb048c08f802aa0b7046408b802aa0b3027c060505789a60eb4204418d831a061c31782d70c9a415638c87cd0f792fbe19283368177021405d4a5f94be2fbc16282b914a12fbe52f8bef056e29da52fc2c3056a0b0452f505387a638027cdc0e10bae0982646ca93193211c46464ef3a0a63bca134cf9b04d209e477d4f9b9f3609ac7844fa39c8a386c13a8e609de73bcc788826b1f45414e13d826904f23c12779c26f04fe3bca1aac34306a9) (q (ReplayFast.packedGroup 6 0x12628f9c1ed21ca45d416b51f183da43928f7c5d7212547b61da91eb82c212728f4c147028a041c82d51e78f4e16e28f0c3ad23c1479633f81b10af6478e042907c8eb71b0c3ad51e18cc219948efc49d033e1bda8d3c7c902f146262618654a2f31b5438f51758e361c028b8c14f0c5e45c40bc51498af64522368c4b30da1443e0cf849c97bf106483f414d81e205325edc30923b12f5e2b886f6978714fc1c2444f8e4605443168191089e12325a5c1cd0d364532571c1ff03f615c48ba423395c62f7c5a58bc317be08cc8c483150b023f9c5d5c23b0b152d2e5a58ae30466462418a8fe509662f5c0e591270f0619ec34b8bab17b615ec8bc91a696972b8c5a581b5221d2d2e5718b4b236e443a895d0e10f712d2e119878b0f221e8c396915b175608c45a587b9225547763b58788978f3a247f282111e6508ce1198bde937b064c19f4233937a2b8c04281b123122f1c18a8bab1cb2025c8ee8bdb0d3208cc5a5809f017e1af43c591b717ae07348a651dda31226f404283151cb22f1c5d591830af62f5c7f3869b039a0fb427451db8eea1e1a8eccbef02f2475e36a872a97a3028405f4bc7937a06c48ad872b0daa1afc18691b9017e42dc5a580a1096a12b45e38bc3229e2f428ead19506b1474e2c980a120f947462bc91baa363053c8d851cf8dfe16da8d8c30123611b6635e86d88eab1dd43aa51c18f3a16da360c595013e1d6c3a986c10e0e1e748e051cd8b2a027c3c2878b218e1af43d191c1a1ca470405f51cb8c2619e28e4c39d238f166c1ff51c58bb619e28e1c59b03e1470610785b6a37f18e417451bd8832126c3358466a377027c2ca907ca2b70c348ad51b9813e02fa8dbc4b30d020dca8dac1eb21c946ce0a791b18c5e0b5a8d7c56703f946b634191ab97de19343cd8726a35307b416b51a7845a2d2a8d2c4a109c9468e02d80c0a26f070489b5125a24a16da8d0c59522ed467e25084e2a33b0e6c1ff519b810a46428bbc68d22ed46660c3913ea32f074c8cac6ed0e71464e82f84e0a323027c0f680bf21ca463e86386b8a31b4174159518b814610028c4cae317be0c8411b822b047226f45a58bdb230f06c4042809f0b2a19fc8c2c57b20f9460e259913aa30318ec24f414d829a05da89dc1b5010a446c89d878b030e1af405f51358b2644d28bfc39b07e945f604f913ea2f70104049513f97de44fc05f425b8c6a056c12d82eaa2f316548bbd14b225216da8a8c5790cfe12d40a8862d073a19348a8848ea2eb058c24e5173a1821b6a8b8c64d0f931b5c3e4516f842a38ea8b6c1590c620b5a8b5ce3f042a3e5a8b4d0f3017d459e1ae8398a2cb0d7421e516386ba0fca8b0c197034605028afc11b056542d685a8372a16f42dc0bc515da27e2fba8adc68317dd456629d8404a2af067c064515582a212b48a9c62d091d454639187c6a27706d489d514f875a10228a4c67f2292446a891c62f0f7216540f6879d218e1c6489181f0831b18bc326818d0f7a431c0f8514d898a13a232ac3ad0b77058c31d849c8b6b16ec32a85b4a29706cc8a351498f0e1e2c3cd87a32289451e3468beea28b193432c85b6a287072c83751418b2207c289fc6bf0e551bf65f7821b0dfa1ca289ec68f17dd44ee88d9139a18605e289bc68f17de428c1b9513581420ffa899c0a920ad44c63d185b8a25f053c0bc512d80e60262895c23d17b544a639687a8a24f072c2745125a2421382891c18705ad44863c687a6a23f41ac060511d8ea61ae288ac59b044543ee83585b8a1e71af436950e78d4e1cd2870d0e30c9943760d18146a19f137485ac64d21571e6c3c350a9a0be0302843c79b0c991b760e3906e8d531aa436e508383221e4a83ec0bf0b6e41ae36087a8a0b3147c88a501d86ea11a2110c62d04413a0e05080c08fa712cc26e47218e421e423e8c0e90bc2098a3e7c64b0a3219323e6c1dd21f51f2e020906a82eb06c40ba47c1808202423dfc4c920f91eee0ec90dc8f7319fc87047b78a42421a3d9d0ab215102ee0d880ba8f5b0f4480e47a587ae43ca3c7c32b1d051e0e26890e686b70d0c1ad47778686433a26fc03d2105088626590b483e30cac11041d783ae07c21d5c34707550e9e0de905886e7132426f4345868a0dca0f4c1d503d1079e0ea81e683cb07540f242238656088a169c347074d077e19382d283a7074c0ef424d83b20932124c1d904910d5e1a183568e5f00f41aa4415869210521b7c34506dd0dc61a2837088230d2420844138692104a247c4cb091d0ffe26783fe8d871cbc361472d8e5e1cb2390c72f0e411c1e39787068d831cbc36041918f1e064236ac78f0da91d663c787588e471e3c3bb46bf8f1e1afa006c72300191bb639186ec8d6f1c8c35b470f8e461c3a354c7830d511e063c187808ec71e0c3b147a38f4a1e8a3abc7a50ead1c0e3d287028dfb1e9437e476b8f6e1daa3a3c7b70e8d036e3e080da8f371f043df47758f821dd238dc7c10e351bee3e086fa8dc31f3437046ab8f9a1aaa3b9c7cd0ee51d9e3e687668ea71f343a947198f9a1c623cbc79b0f591dfe3cd877e8ee31e6c3b847158f361c523bec7b30ef91d363d9874c8edf1eec3b747138f761c4a34fc7b90d3d1d763dc875c8cbf1f4c32f47958f9e197a3c9c7d10cbd1b863e5865e89ef1e4c27b46df8f2e13da36ec79509ed) (ReplayFast.packedGroup 6 0x2e64033827104e6342a033cd5f173234ec033829f1715019e01f852303a61bac39b83590d921b8c3768b991a220d0c06880fb01f205bc6c785fd0e12069433a8333065a10ac23382991b42173c126824b059e0c041798d4500ce2da214cc32f065a11fc23a8c2284070a646798ceb04062e665f08d4a8407148c01f8343065e0cb467a8d191aca03440e986e30dd61bb436480fb04062e641868b9c84072e2c16782031a8d33d668885cd0a4600fc69d80d103a61b8c384829f049533ae6758cf499ef148c01f81d299e733cc68482891aad33966948cf71a7e33946ad4d3f865e0cb418e4d018a4217340e9824b0e121b8a355d15b0d561c9267fc1b323b133ce13a82731a3133be06c85cf082d091e947879280cf34ec0ea832f0666019a101cd3b03aa0cbc199832d048e0bcc5a2806783c6078436f869f0aae019c1014ceb840a084c679927b1a013396102927d1a81334614f82c897c3081493e8d3e971b15942c6470f849a1c3c36f4b8b865e0cc41968b8b171a0bcc56847b78d5a1ce22e4c4f1049504c669482410262148c290851d19ee35346bb8d75051a4ac49458d5a82634a0c3db8d6b007e04c42e48cff19de034c13e81d30dd61b2407c813319a11726688803f04fa074c375873721160f1404b44458026008404941318f6e344469d80b71ad600fc3db827d03a61bac37486c90d6a1e5c95a92b7026234ec01f80b704fa074c37586b5256a1cdc84583c5065e0cc467585d704ca004c010809882634a0c1978331065a339406985cb210203e42f885f302620afc163844506022f82222c5e5250609041978331065a0afc1638be1029e111425081790d9e1c6416a923b0b9217ca95bcd3b007e02dc13e81d30dd61ad466892b5809604cc02e52a186660cb42e0823e9b37116c1b4840a8f6f0cbc19892a123fa142c14587b719ee356c6cd928b840a35023dbc331065e47f4133803f0f6e48ae94587b094530af41638a289b370cbc199922a8f6f0cc419791fd04ce4a842e28f9b0f6e17c46cd47b786620cbc8fe8267007e074c375873705164a8427e85c50a0a3e6c1ac83890c3e15542e08d9b1abe1edc6ca52b380960182958c32f0666159c91552af890e0ea2956c333065a08fa955c0d301f14aa609d9246a54f074c8ca8356a54b2f9415f8c3aa54709fc0e952a1865e0cc494fc0e104c9496e92d86ff0f1d4a760268060a53700ec0999244a4f3142c30051d5807e47540e94d4d865e0cc46bb92791a9948ae038820299131cdc1ac4a8b8ae201ec1014449889232249158a8aa533157c16952979526323694b8bfa88931124646846f08ee2a3a94bc2bb057e312294ac41525271a9c39f52918a4209d40e9508da11a01824fac47708fa27d24fbc9f7130e11c4500528f899e028c0c8528d92e60af44bb519784ce465c845528b8dda074a8ebd1d702ed4a2609d8060a50f01ac2af83a8a50b17042c54b4f969e0afc5155283865e0cc4940c0e90bc2099293fc3eb06cd2fb662c82bf17d949f6197833324e549ee1978333235d443607c910d0be149e62eb825ea4ef0e441ac527595aa2b4c17a8ae4a4e701c40fd4345809a0d1283cc03b01f241e40e95271887618a2937c03f227149b629d8384a4d7188411952698b9e036420a5267826e03e2932ca49148e12945275263971e28fc15d8b9ea4c317c43cb86e8a4bf17342f8525da0be48c292dc5950b6d48b623b922ca4b30c9c31786e0a4af1a3489fc1bd227d471656b8bbb06022e6a2efc5df23894956317864ca4a7021c0d88178a4a314bc839524f8d2e449a926c66308d1492e30284730c4549260e584eaa38f028c8e351f7894a18b434081b5236e0c4c8fb52478062148413f924580c2490e84681d2a483012c019806121a20d5291fc1630c76126a8fcc68123f148f63498628814b0294053802aa477053c31782d4a47307343c152378d0212941b952358d2641ba5e8c1bf17a148ce1ae8444a46306fc27051b3862a07b48d9522f896605e2916c1130c0a11628b8c5e5053144e62918358a15742ac32850d9860245c2850c47d08e232e2658d05d005609441584cab80e2076c8504c6d836a0544253913909b92e5e86c8cc90b02325a551caa715662a042398aa2954f2e5c6368cb094ff2a9c53f4c79995648b42378c79094a321a916cb0f096631ca655c47908da32ac2528cb8954f11ec553446b824e11aa81cc4a5144931c631690b494ff40e4638847d14fd40e6237847115092a9e23c846d154d401e52687ad200e0f5c81c522b88fa3232914c46f14352cde25784b109462cda913c41908c52f5e0ff85a317ad44f60e08725227948962d580b3081545b617881ed22d9488e13391fd1de5488616b921d17dd487e0e081ed05e218c40ac913d05ae487638d8726a43701c42b381fea433070489e51f38c6247ca90bc1b10cfe021c8e851c18dc2470285bc1b10d7e1b5485b5215814206c4909d1b72423417c05f51d38d1606fc8e941078202041c01546d98db202fa907c41908cd4816902815d04b9483602581e8a40b4254902825ea41715bc10052098c5a1932903d17902ed48162ef849aa407027c88f87b88eaf1d5c3c55201855a1854131509b8486426a8ffc24305a947f6070825ca3f7049c23451f989ba47de855864a831b07b40c650b58d0242d28fac351069e))) (q (q (ReplayFast.packedGroup 6 0x15f45e24721836a053c921872105a14e6e3c68ab9246e2ab29ccc819057e22a29cbc10902894e5608d90f8a727141428585aca7230b04119531785ca4c5c173538da71a0ac29c7c5fd24794e360ce82ea883f107c1d68496a717010408653898ac2161a9c3c1dd055d4e1692c862f06021ef43255383a4760c040a79206a70314dc2aa52ed8b4e4bb29bfc25705cd4df69ba8514a6f7005c01280988f0713143c1537984a60aba9bbc46708c604941c1537586a20d34231537383ba0d442f08514a6e31784221536f8b1e11a220dc41b21e94db60e384eaa6d702d40d55369836a26429b3c11d241d1d563aa91c8a6cb18b40a8864b0f931f240bb41df8c5e077a9b1c71923654d8616c81fca6bf1afc38f535d849e4212855c4b3236e0c4c8555101a2020dca97cd2f91e6e3a9413b8efaa6b70c5c1328296a6b3064c24d535786123f3a604c2c7057630229aac4c509c54d4e0ce82b0a25f06d417e912ea6a3181422d52438d16138226dc68b09b50176921805ca69f00fc8454255852e095418e534d88f611f461d4127824e0aca9a5c0711bb933ce29a8cf2a69306542345347832a41ba7c2cf7d1f0a0e346ee532d81ce4cb23bac7750e4d4d160a891a7241137e68168e071bf20e2c6f9502da05a3ffc1c79018a05b0e341c8902ca65f4cbc24e417d85b20a5a0bdc17b02fe05f295cc4c9257248ba861c4b3236e430c0be46d18d021b429a1ccc7156e11c465a4a7b94f630bc1638c64a6830b6418e4bf598722fd415d8a82a67f4cfc9a08971057225ca9a0c2bf058a26aa99fc9cb04660adc4c3533da67a08cc5ca82bf14954cf699e82c50572297299ecc09056e2ada62cca75058a3162167c28d059d4cee0378090989715ec62553398af615f463353379e623c541c88dce991732742378c8aa66b058c175533388fa2612998d2411db94cbe0b1831ea65b0b6c131532b8986106421e50838c0e044484153298d0e06ec23e84e09b63003c6d853219e6e09bc77d4ed984ee3b626e6c0412641372e37a874121211d9e3b393291b960e2c6e65329871e0e44789532780de02623b3cdd11e320e3479247458ece1d12992c02f1b954c8e0708260a64304340108090a63f042414d531da1a21dda98dc78b26331e8c2d8531780ee07fa8abc03d22ad340613a8d0098e31294638525b8b2a496a94dc27d253548be0da922ea2470bfc891517d837a45f2368c2fb0da11eee13b87baa5fb14dc97e52eb837e4baa971c4a725c54b3e01d92cea62b14ac2c353138072455a947c32b251d472605191c8a3070c548c153098a464c22988c12305654c3e184914a840700fc101523b860248ea986c4c509c9456e0d9915aa36f06d48db530b838e42f23d2c3430f491e0e0e48782a61300fc1ab530780860f7c89652778a3e49da8cbc03f232d47ee30d91faa60b14dc29c867899a309ac66847578a5241ca200c3730eae1002981c27d05023752980c50709fe155297fc05507014bf62b085250a294bee02981aaa5f34be413982891f814be676982751d7d209e2ef8262904b20944138514a5ef06cc0de81b912d94bd63be875ea5e7250c2388958a5e32e0c04f8a00a5df164c6a652ed8b4614528f0c4c1075a47842748193032e127433686f6a5d7027c908911a97b706d43478bdaa5d302842c98400a5cf01c410052e58b26356a971c15125bd4b860da8176a5bf06d40bc52dd857a0aec55952db8b9a092a96cc4d109a631d458884b318f54b5e2528a94a5ab1d7420a45d58baa109a969c0d320f14b462eb8600a59f09f40e952cd8a56424c2858586a5970b6418f4c23890e308c67552c98042004c04852c7895a2ca26a0c03b1a81499e0699266a58b109c2214799807603e22c1c7990b054b0e37786aea58301c40ff47438d6e1d0a922c031009649126a3d2c11a8e2922960c46f08fa291293fc52d008649fa95fc26105d5330e6618b40a57b08ec2c352bb8276490295cc6d70cbd4ade2e585f0a56300840864cc39986129c66452af81c20432945c567040149ee64c84a716491d6e3ad83fea32702840df91930181352e26a84d31a9549960708262a3b3159c2c351c38bae0384147826286e3014429a8370994311f465042998d4a1d3414c51ab8b9a147c13b80d10be20afc1254003879215643af86a70e9a1cd41d4800306b546662ac83cd090e0e8a5decbbf15b2129c5de51578796422a898c50b084d434e1388738a10301ec2b883c2a073175c1314db1803202426d0c4d109a649926c7c4d509a635126bbc2d90631287650e8d77155612cc5574d77894e12b455a4d758146470a6b2c1b50edf355c1b9473389021dbc3994d5b8d16446c6abd1210b7135368988728954f187c26884d508fa2a9a6a5c0e3084d351e23b8bca9a8b0d448694d418512074a69fc4d309ae15941dd4d19896a021c0d8867f061a46648ec4d0b8c76058c1744a63861a0c045314d098d0618b48d54a1d943a40e450f49f78326455a4fac9f513ed33d60e592348ec71b243b180f908ee1052679c05103cd33ae03483cf255d33961038de0984713cc20b4be18a760e0a5ccc2d91d011c363b1870c97170b64100446b8ace1632199c57107810b3e16c8262853301a42ac83d105a509c636580f8849b186c2354203806e00c46d8416f8de21b92033cd290262339469f820319d6) (ReplayFast.packedGroup 6 0xe9c83590b0a8fb0da4912547b8ace4b9aa3cc5930b6d40761ba901d0346102a9a8c11308ee4d42a3bc23f28d702cc2d5946b081151d63459230884b0dd491240658c1e11a2031c425093d0006032800100c551ce34984e2a8e314fc33c546fa60a1552a36c69309d151ae74082288bab111c2ea843e8703014c1c054698b2a518aa33c1bd17dd51960de868d25de2fba37fc5950b6e1bfc11154638d0a16e2a30c5090a021552a2fd45f173e0c2c5dd545f86060c4461e545d8b26509a8aed15d0185516e27c85030b0d401e0ee81170236401aa2cc38500a61bdaa2bc1b1062a02149a253998ac6161a910c6852731451e17881ed0d1a16548a381f10302061c91051478e02431c38d872505ae05fc8a354199aea471c3ac8704a807071c91a40fd8a464b4a07bc0fd000a03da6b2c68b1ac90ffe1ce85930cfe15e4254862d0b621e9c3918759091e061c1ff53bf81a603447d54c13a832304a65dccbb199212b459c52b5805e4ad29bcc1b7280549de2de93bea31718549bc475b8b36462a30dc03324ed049e30d8126889f132c227470f899e1d6a0ecc1d90e1d1d8e06987629f0b3e14921527b8d0e1372649d27b19254bcea2b92f31065515ea2b882b08ee24eaa2bc47d08de2092a1bce17286d51368b7944d1d16081c79a4e3787c644b270dce1b042a083c7734e1b9c6e082470e4e179c36085c10682131c2d386ea238e1b041238d2a23c215288d51567988e87040e3e2a2d6c5370b59514e1ba91faa8a3067424d544f878e39f2953c2071ee54a66291803f254d45ae8b59298a89b45bc7c7544b8396435298dc68b26360dca8b7d44b041245baa25ce21041e3baaa23c20f042e3b926d6d4471b5945ae8b58eed041e3892a24c20f042a3baaa23c20f042a371a94ccf971d2a081c79e493f80d64a62354ce5d1e16081c7ba405180a21aa2417c82f127e11c44aa54458b964162a21c5cb0be54f4617993d08edf1a2c3b74dad9b5a08246d54a57857a295a672cdb719ca374a847c04b211d45ae104916a9d5304cc754508f8062423c0e9409b8806026aa20cf1b1f0608147e8543fa0b6051aa1ec2051fdd50ee01d8dc0a87314740e9541b809a012c7ae5413a8262bfc17e8c0ea623506c988514b858e2a3a7c2c68b1aad35363468d4d229537e67c28df904121d9aa09c30905e22bca9e8c14f19fd2fa615f8be8941f283ca095311a6224f42a1bce5f1ef2081c78754359d163f9c1058f8e98230bf46084a0f858e283aa19c015004602629f8c57d1d154e666ab9242a5bb4b749f882c714b54df69cc937ca863054425392e0a85f216c253894c97ff18145ff53f388d229fa52ac2bd058e29529ccd3f3058e4e6226dc4db224344842da542d98060aec558542b88fa11fc61b4813858e0af440950a383821a3c27090a3243150a61f680c8880f0eb420354278d1a16cca12d129228d508e046808f20b950860ca81a30191507e24e8426a83b0d341a58398a8374c440dc81b3143d5066a0c82f5061a2be2a0ccc2b05e62cf2a0bc0e9088550563168151095a12323e4c7c90c99504e57782bb14454fc696e8c04a6fb4fc441a5009a0120bd41868afaa0132d0c1798c2c981b2aec15d8c0c8837106c9be500784c2144482d4a4d871a39aa3d6ca4d200e1eb41ec83d5201150460438e5893b7276c18989aea81f090c3ca871b2475503602881e88fa719f423e87d2a81712fc91c53a5a74a46c2a04c2f905f62c22a03d36f14fd50160e3914c85070a0c7695403837206bc4c853f9a7f229a2a00d401280627641628976a8070b041618986a80308cc4d782c712e14d26823827f266d4a36127935305cd272e9a4906e9383272c94682c7057e27024e5c9d9130e0aec4e553ff8d0210029fed3fd060e0c344c653fd933a0c144df52c589864b125bec47116f92dee23e847716f527d609589f481c7038c21e53fb802a008c04953f9858a2e7a9fbc2fb15e54fd60ca82b2a7b34f646ff4a0f94260af450753f3a7320af440a53f191f20aec45e53ef88fa11fc48453ed9226256423d8832a7d7142428785ac98272c14609830118ad4fa62538c42a6874d0c9f593e915614fae23e8477195d4fa62378aa4a7cf14f41c353e58bae0982604c0a9080d029e053805694bb297415e8a7497db30245f653e3883a119a9f0cc3919060b1c5415311838206d40dd8a1299634c44658502da05a381a9efcbbb176e12945da53dd9a8a11029edcdff201a0e3481253d982663b3a9ebd1fb14fd4f56294938098b331645d453d38a7a0dfa551c01d0032003c82e805695032a041638c7e94ff29fc551536fa6ea4dba177c2ef060a0c1c57e53d194e606bc58253cf858e0b0c51f53c7a78e4f169e293cf08de24129e3d3c712b54f3e23c93c4a79b0b0c5fb53cb8d121a346414b6b88f211bc5b553c988da2cb29e3c94508da24529e2c93d08e6242a9e1c47908de30ca9e0c1b521854efe292938097ff181c5ff53bd896a12b464853bb91be212c182888ea77301bc03681aaa76f010c04853b5801e004405a53b380a60e0a9d8c56b03fd4ebe03b81aa996b4ebc65a846d19054ebe23c846f18dd48b6916840f247d4eb61a8834b08794eae007801901314ea62618496a74f46cc9d2d05524a94e8e00c83828f7f129c0a887bea7430d4491f8952a73f15ac0fe539d8af6)) (q (ReplayFast.packedGroup 6 0x16442cd840511cd1156237847d11d254c440c444f8462060c437832b11c623c42648681036a12cca9588e9111a23b40a8862d08ae54cc22788df0f4e1efc473859b0f26113422a907709191efe1a6834f080a15342c885b911e9115e0a8952b11d206d4264818310de0cac26e87bf0f0a1dcc24684570dc2153c2ca88f48463060c437834d069e027c05182310fd9223647188f10eaa0d2c1a783512302130c44685fd0879223646286d11119238e3aa88218d261314a02953c8eab2084a6492df046a239c3aa88e30fda12fc92748e386a20d3c41094c9046a239c3aa9181118a060c43780a311c612d40d8808722d14b7e41094c9069a0d3ca9188f1036a1a0447184b5030621bc1a7835111ce0dcc3c287870ea643043cd91c9238e23b48c088c529da0f44a94475591da238c25a818310de0e743aa82209043238c1a5834f26f640ca11ac34d069e548a118cc0911cd060ea96823111fa060ca9c823511ea13fc286831d0b0e15ec7f34183aa7254b411888fd046a23d433f952511ce164c26788490052007c27f80250a1a0d2c00b834f06a2460447681510c5a12b48a888210b0e15ec90487c70f7a1b541f9807f25be4d144788183035e1b8440c88a9280623e2a9cd52d046223f418a8848846b08d4a96485590aa54e443155478ab20142aa2c34d06a21192aa1c34f06a2231c8c08906aa8315ec92a553faa7e256c3458962aa7f1a143438956aa5b08aca965539aa72257aa9ec0290696005c1a8843f087a17f4086553b8b264c6c2599539894e254aa9bc47110153c067a1826f1e01215642a84ad0966252a42ac859094a21528b4d169010e53b2454c34d06a2181c30288a9049a23a2a96c22f2a5954d61278294aa670d4423c847b08da23e440c950911d1488623c9220aa5b54b43f65531869a0d44a97c11d08c954b6a9288e711ea164c050884923ca23f2a95c60f26e954a61809254aa4b16aca925527918a18b48c088ecaa4b0d341a780b30819548e2d08404aa432f448c78d74aa3f15e498d417d82fa0a6aa8ecf3704f23fa2a8dc11d028554660dd81c114e9545e0da84a72201545617a9254a16b12cc0da90b4aa2715842b186789fe309fc13c8ff0aa23022ca55527989f649e2a87c27d23a94f8e30793e2876f02b41db5333a66627faa86c3c920890ede1db86f687c30f8485251d58a464752a85c0a92945542608e860f08cd476e0a891daaa0f06d42538372aa0b4a9c78455038afa12c498d55018ee6061c24650e3a1c616caa7fc1c520cd53f631c82eaa9f704ec94e54f980964a22a7bc4391d7553d603d857103fd1d0e3a1929c8db7141427e855481b7036c36d54f3842a3beaa78c1c70236051aa77c61122bd45760de8309010a45723a4c74921c953b60a7830102f152ae2569344a81316841be840aa4eb1a54a5551db836a129c86f91db09192a2e0fd80ad15150bbe93a82ef28122bc28cec72b0eb2164c050919d01421cac39486bf0f4602fca3c807f0aea0fd28e5c4d5239553ae2ef8264a21b172c069910c884305742108498a9d30f2c1aa54e785b60992061cbed156d02f605e8181018553960ce82e6a9c71a0c0a884ad19fd53860509256a9bf0dcc8ed848ea9bb1bec380537f8c6a4dfa890d12122354ebe0fd8075275d536e23d84e09aaf16543458d5728e9536634594d3a39a51d28cdc1b123352a4ea698e8c9043238c470802a903f208440f802a948329049c88a9294830b0c1638a40a9af5324819424b81b2092aa6ac0d91a01534e80983d7209953462a185490a29533e28785010b195336822902f07a23a1aa65c57d0b0233322c2c50f0a021612a64c50d09fe1612a63c50309f615527c1c1db0451094612882ac9c37386c7c18f1b040e39baa62c1b9037a260a028c1d500a1530e26a84d7072e52ca6a5cd4b087948ae290922b2885530629285c10b0d52fe01f803d1d3d52f629690a4a977010c04954b9838e050a8fcc4b3036a47e2a5bc60f08c552d62fd85f70a2952ce29d837ea75305849d451a7a34e192aa58c4c5295f072c27254ad875a0fbaa55c1c5067d52a6a168c52a9270d3c2959492a03b1994331901ca753057401551b587664ea22d3d0c723690dde1bb85a7081546060b19180a94f15d41f945dd83da1772a52c6330c6e1452a51c5a10ded41aea2d906aa94302a420546138a72184c28a549b833a119aa49c5650a2901ae26784cb00d6157c1d552f58746524c24050e7899e132ca4d476d8b96132c2668410896f132c26685cb09024bd420844818996132425b435b899613342e5848106b512de32084b68903439c208436f890201343b686a106dd527e26684c9026a1204a4b87718eba1db239fc7710e7d527603680730ded0e8e26784cb0ab20e8aa4dc069074941968329496a93305b425c5497899613340698412a92b0e94a49c73b0ef552461f58096a91f1a5c271424b8b9e092a8eec5590751116e92191dd08b5139e34984e695174e7c54586f6a91b0cc43088678866701ec199548b838e1392a44c61708d1482e170920aa40f177c12f45dd829e481c8d845d98bba176433c5055a0aa0b5a2e8c5d30ba219e2a43c1b1062a02140bc441f8c66107aa42c1bd29070c2c5f751e38362478aa40c1bd05e22fba88ac0a3222951fe1869430a0d714942aa460d8c1a182c28a43a78d1a) (ReplayFast.packedGroup 6 0x112c797835104fa38441038eb483af1444133802904c60b64166826106624cb4012834b002e0d44221810d200e075c2af844b1d223ce41038f948abf0d3473d8f29040e3e220ebc267118e09fc00f84ff004a14341a5834d069e3c4c78f8d271dd2387c28f80690796083c2af93131e4e1cc437c873b03ae24fc10e83fb0642161c0e2823d26d5231e1a8844b04fe3cba3f1c0fd0fc623f447c843904fe20461a683511f86112c7db47e381fa25142868507113e13fc2888825118e10e428694c10fc6204413f8e18902321441a5834f011620423f1c7e31ca1231e46394031279231e62889470bca214413382ed094206d434088c7098624e43168151234e1f8c28694c0918f136446348fd91fa09f447cc34d06a23bf42258ef6913f03f4133851109fe04ac46b8c510bca180444f847508e2099c09588d711f204dc47ec34d06a23b042258ebc91f323f407988f910b123f61a8834f0a22099c0148263230204ac46b8c5109fe18042f282ed094223e442c894b12be242c0d793650a9a19fc4ab48f9858223d686b823091af00a400b810c913f03f413382ed09421444014834f06a2227c1308263066218448c082dd128e24e442880f3035e4d9433f8681128224f426890ee913f03f41a5889f1dea3ebc13e94f6913f03f4428812b04ce00a400b834d01e6043475e838b111f154c48247e3a9e61f8a408c3f312351f8e7e28f0304fa10e476140fd8a1a03f43f18811111e0a2c44f8f051ca20854a608fc4913f03f43f18811111e235c17680ed0a1a141c08484ff0a22209442888f905160d2c44f8ef51c8e0854a608fac913f0d3447a889f08f60e2c49e8e49098a0f2c48d48f58a3e23d42e585f120b21eac00292d491f306bc250847d127a12fc49c89470cfa18849b248d78fc603f42508811111e042414580ed069a0d44126952b11f2235c42f880b057e210a46bd52b069a0d4412688fd26fa0c5c46b862123aa3c1247ed52b069a0d44126834b1f5e4df4310831711af20d44b588d7035e4e0a47cc34b11f20e2c7d448f9913e0d341a58fa51dee392429183cb232d227e1a5834d069e3e9c1c58fb0911f00a400b810d2a62224a408c511005220441458261111e11cc23682331136184491e488fa83a223a408c89f10220d3447a844b1dee3edc01f8621288923d61a891d51df9227e408834d069e0d44239838b1f623bdc7da8e491f6e148c2e59113262520461a5834d06a23eac2258fa48fc703f46284271a43a48ea0aac08519fd03f6288802909fe179421c88f90c0223d4130826305b254ac449834d02aa112c13880fd1d4604dc0a2881081fb54ac449844b069a1f8c706813701f91f8ea958893069a1f8c408847108ea226c44784c50a9a081c10a858b1f0d1f8e83381c30fc6021441f427186960d347318f13040e3dea0aac351069e460444b82ed069605547bf8e69040e3c5a0aac8a30c5a12841a78351126a223c2a6889f21ee23f43e38e231e5a3a9c3918137007253a4246873902aa09c247ec88f0a9a13fc286835111fa38f42c382091d1d24d61a683510716408a47ec4ff0a1a0d44447854d040e08542c38f9291f30a3447ac34b06a223d447c844b11fa3bd47238ebb006e4efc93386c50d8e1d74374841509de4b3a47ec8f511f252fc1c588fd23aa3a7a47ec38b069e034c47e8e191df2499c87694e891fb0e2c2918137220523e61a5834d069e3ec47d28ef71d7a3924a5f852322ae43b493348f586960d341a88fab1dfa3ed4760838b2a1d23c64788211040a38fa478ce2504163bb2476c4a106960d44426891d1252110c0d9815122b603b48eb48e9842a3c2a473c2910641238e30882ae8ea31cec398931287570424221400d801a1d441d548df867e4df2463c34f06a2131c8c0831e918b139c30048a9830607fa446c34b069a4f6c44682671152475479848ab849e0abc156866b29c922a64468351069640541a79005283a009428688a9030608c44388239046e07fc48887f11f0207b4aa188c7090e0c5c8748fcf1216082c97548a986963c64a0e88ab058e22a448a48ab869637c41a68ffd009a507440e9247028a406c1489357109522a627f850d0696153c48b8587122215ec80c488da83a144401488a9111a22ac1308eff053e3b7a446d41d111e2234a0e8183046208e411b88c50fe122a6a0e888f115208e444682309153507444788a9111a060a454d41d1152223c46287f1046e4e5411882c110392316a0e8871122202dc11f909f103a06dca6c90d7121522a6288802904c23ef4135888e911b0b0415a82c3103a22aca778914910f09fc8ea48758b2a164c43a9525123121be2ca8593126a54944434849a63a018240cc66b0cc218a23dfc53528191d5611b8231846223f2361c1bf017d1376226848c88af48441b9445585fe0632227c1bf263508c642484dd030621bc1958755089e23e4454867d08ae115447882310d861e5438d91b28d87132c26788ed23c2239a118c231035a1d5422a930d11e108c626e8351069e23148c088ed02a2113c47c867d1152060c437832b0eaa115c265865f08aa23c411886c30f7e23a408988190fdb1314a4547bf821e551226ec34f06a218bca93445588ae113c47c867d1152060c437832b069e0d4426481b50966115426e87850f1a1e4c92c952688af060c437834d069e)))) (q (q (q (ReplayFast.packedGroup 6 0x11940ce866b093e0f1426387e701e5088623e885881fb54ac07e847b08fe256a07ed5312a5620b423c883481e703f40798945044211321a0c579128108864a3867d05da128426284bf10a2246c49c862d02a208843fd81b1010e18848d3422192360d2c1a7841681e703f44a382ed094203cc49e8693104212fc428891b12720ff40a8892b073a454411089410ef2492436b92530ff503ce06b80fd0a2213fc286834b0a0e0d4407983410bfa110c084888e868308c412088930df2442415a88b081e7251c17684a10a2213fc2868507068220940dd848d11ae224c62885e510a206ec34084a1069e0d4407993651272460436888cc891b0cd40c1887b05da0d2c1a883170bfa2334428844301da17721a0c34b06a20d0406d88928683090488488b109b20d3c1a88243119a460447c84c681fb251c1a0823101fa251442880d70482144427f850d0a0e123448d84f5074a209423e90d7127913d64a2851109fe0d2c1a788930c020c4c2f48fa31fa60f2c7ef448d81fa1314226d41d278d0e9608482928683214407e8945128e0c3406b84a1068224e425f913712790d0618681b30d12090431082c326ca224c076829281fb035c07e82310482144427f850d0a0e0c1c44982b5116244242af43078bfa0a5207ec695128e0c1c4de80fc860f2144340867f127a231c41083412822246a07ec851066a251c0c1887b01ae090425080250a1a07fc18a82e31c2e4e9c46640d79086035c07e885082cf1a5419f40fd81ae218c06b80fd060e11341d2885902ce11bc42f444daa6e21621d2c4a110b211bc42f9275226e08c21aac34d069e0d441aa4307898a0c1c405847708ea217c1b6c55310950d5681b844b20410c1e2ad884c82cf0d2c1a8927504620c1c41f80db8bfa0eaa06bc0db01ae0e9407e8935127e00e4246847306aa1ce4365844d08ee187c25084c5097e24a448e867d02a2059c21c836c81b7113406b83a508ee03f406d84f5010e157441c87db061a450c34d82308abb0f142adc34b069e4db4a6b44f5898a0d04494444d81ae0e9407e844d091a022c06d448d90d224d41e5893e889b11bc6f8815108ee20b4239861f09420d341a8895f0cfa0c5449a893f00720d5439c86cb02ce10e4084889b0bd23fac2258fd882cf18b428884ff18a2059c2f286010c96099c3e380f90e46034c24643a581ae210c07e83a5283a4f121d2c94706960d3c262891b074a1fec20bd24929ad0e9618a9411098a246a06bc84301fa0d3c06b83a5128a1a4c26284bf1236251c49c834107fa24ac1ce91511cae250404392490ff50ff6a929143046a21ec3fd921712810d061868340874b0e9406b80fd098a0d04186892912d61a4c06d9143010e201a1d2c0d701fa00a400f8025002e21a449a893f0796131449283a5087217f4448816701e6207c93a81c70462419c15a88ac82cf0d341a88166874b12fc262836d91da0d06874823082cf3b142258ec881af210c250834f06a222e406b893d127206d48c088cd128e18bc91d868106024e0c38c80ed0f7a31442f2864a81af22e407e8df101ae24d406dc0250a1a0d4406d844b1c460c24102818303fe38f206dc0250a1a0d3470f8205061222a471c40d781ae036c108816682d7400c2258ff882cf0d341a783511e3e112c79640db82d611b41a680db0896059c21c82111d45059e225834b069a059c1088f1282cf01a41a6803907960d5439887350e761e5c1d484ed09e6059c1088f2882cf416418985ec81b70d341a884170872036c1088f2281b705ac0b3846d036a114c18a834b06a2036c1088f1681b701a4266834106a200e41e583550e621cd439d879707520e9427684f309ea0db41fe85ed0d3e368c06d441782d60d441088ea681af11b41a6835110d201a449f803907960d5439887350e761d743cb83a909da13cc2ad855d1fc206d426684a10896113420b8d5d01a6035c0bb8ec50d9e10e43708fd90d0217b249fc34b069a0d4449f4df186960d341a783511296460426188d3123e257c1808869126a0f2c49fcfcd08963f1a49ac34d06a239542258e5a91fb475ca33488f904a11ec44748b9917223e6286834b069e53041f948c7928208f43fd47e3861a1a3c0da815122020dcc076878718a21e6c2f287e2917b17f498f48b9890a131a434c34d069e0d447ea844b1fb9210e07e834d06a209349ba84652a5654c4331819511bd2056262884c8fcf4dd4331834d06a24d1c23241d7869a0d44232819526ea198ca98952b049a205445e847d116a13ac8a184c511721f9c42188ad1182346490b818310d103f607e826703ae54aca9888d70a2213fc46348118c2218a20ebc0fd04ce144427f81d70c3e2044463c60118a1204607e843903ae231c47c86210a22099c014826110220ae445848f984ce005c014909f0219231e1618230913f06cc0a881768fc718b4341864a8df3144427f850d0a0e157e160882483af03f413382ed0a2200a427f850d0a0e0d3c1a8889f0fc60984131918103ae251441286110abe419c0e283208abf24e44a3862d10a20544250834b069e03b421c8629247a19ec49e84c7036a529c3e441d78a22099c014826305ba0b6413084ff069a075c21c86010abe1be4463820704fa3832463c27d1d611be61a68ee91c3e083c793834d1a4e184419884ff0a1a43bc2c3455f86a2) (ReplayFast.packedGroup 6 0x36b467242358e261b92118c32502a21aaa110c6110565060e04f9173290d05fe019884882d705fc82a401f899e007a07ec487097903ce0df90a881b74304a4340d78602441a049c2390b0d00a60c982e8804b0b8c17281930cc20cfa00fc59b048d005e44680290696005c1a68351003e0094126937508ca54aca988663032a10f421f810d0522237a012c0fd003e009407984e70126153c4ab409381fa007c01280f309ce257c06d889b0306216404984cd0a2200a41a7835101ae19fc0b59181092e234c131862b221222d4304940e82d703f400f802501e6139c4af867f01ae216406d889b06260d441a5843d0bca060c04984cd10aa252c0a8862d21ee1f1c3de872309ba1b8207ec4d9089a024c236836d004a03f4176822124ea08c4182802501b6228a07ec09308da007c1a5835101fa10f421f85e501da05ac48b80fd003e0d441a5843d0bca10fc076816b094e054497090c10f0e06d486f854d12cd05ae25381b50d024d9207ec025003e08d40b580fd0d1e1a04118927527420c7a11ac01f275903f607e816b81b6009207ec5e5012611b4012801f06960d4421f80ed02d603f42598553122d05ae0da8093003e0d2c1a78953112e430c855807f0aea0fdc0b5891c81fb03b42f2834f06a246048fa84972386052c315910925c21b3c36a87190f8e192c45188db23fe2302049c025003e0d2c1a7835110a210f421f85e501da04244498093127a06d4079894709661a0418993651272460446691c32706442412188b081e70094226809386a2007c1a5843f021210f428884ff1189009600f8025012624f491c82310a1a141c27f8511104a54f40794093803e54f4049847708ea507448a4093906a11cca0e881c804b024c01283ab003e144427f850d0a0e209423e953d1289024e28884ff0a1a141c236847b1049009648284711039007e07e8235283a007c012847108da2072012c01f283a024c07e8235105a11d4485401f803e024c07e941d278e0ca40128231073a036c44d8859060a216403f937b0986257ca71894a804b009400b823c873b0ca404980fd283a4f1c11a801f004a005c236839d046208f611e8090873b036c1fe432981fa024ca0e93c7046a007c03f84a1065211b448880db073a1fc43aa83fd89420cd49dd9136873b4bac88d88710f16549435e8bd112010ca604980fd283a4f1c06d889b003e0e7411b9395065208c21d5c55308de11c441a4093803e0eac9248025002e131404943ab8756507498043ab898a007c012801719ea024a1a0c30d29c503f61a6835108ca06549ba8663069641bc1cc80fd2a6254ac2ae881c846b21441a0893d036a08d4118801f00fe0d341a78947075602dc46383fd09863024495857b2a750ff649e89470d0221440da84a1069e0d4448d84c70af2460486c88cc8757007c1cec025002e02421a0c8f5046b251c42882350a1a141c27f8511073a20940dc801f00fe0d2c1a8830d0582224c1a0893d0bfa110c07690c28683214418686830a1a141c27f8511073a20940dc801f10a201fc0128017098a12fc48d8093127249241a094aa846b08d41ced39711260e741d59397127a224c250851100520d3c1a88947056a22c48848263230224e43f1885087574e5c4499403073b0b0c4a243558906112c06c85cf0ee21052194c2b5116908d628884ff0a1a141c41280f3858e251200fc0f3003e05ac1e284ff0a1a163206dc34b06a2036a00fc8f9003d0886176830d24ea08c20c1c3250656060c44041d78d1a16e206bc5930b2a24c4a928880803f075c07984cd01ae0904014801f004a005c48f846f08e211b4492881f11fe44244568609044215344914221923e24a43408241221222b443a84c709420d2c1a78351230223244268243270a22442f283aa83af50740eb416b86960d341a88221073a05ac1e883fd1cd108861a6835106520d541e58e8f089639e20ebc0f30442075c11a8473098a500c4924235898a23fa0ebc0f3046a075a1fec44b1cc505ae1a5834d069e0d440b5439d87ae0f241fe432986960d341a8901708963ffa11ad36d0441075e1e281d684430d341a78221046a49242a884c5097e13d41948475101620a441187db06d60e740438e72865308842a884c509ea12fc9248235120e212c48087f1073a021c1fe4221865208843498417098a12fca6484f50ab611d448389171222212c2bc8355073a2404a92914310e2485c3f8455b9062202c41c88290af20d541ce88232a4a450c40792170fb513d6014801f004a005c47f8475103d105e194855304410ff61a6834f06a239cc2258e7e865300a400f80250696005c1a7847708e62074262881f0aa2535a110c83508ea24542628551124a075e1a5834f29ad03ce079952b2a620ff40eb881510be088440541d7869a4dd4338834f06a211940d1840d033a19ac24f81d70652180ca98952b0942105c26384f50ab654fc15f895b129e25ac4b1886f099218b43c9878d2a0d1576485847d1229156e1a5834f0b820fca27ac34b069e20b441181b507e615d424685c1106112362c9931a882f54c4014801f004a005c20b84c5103d105e0eb84c5035e0d349ba8671069e0d4423281a3081a0674335849f06520654331952b124a247448c89290996054433e862d09d6450c49187f510ea028484143fd869a03cc9ba834f06a2)) (q (ReplayFast.packedGroup 6 0xbdc47d81dd03b63d247b5829f117e17b48828969058e20da3c7d21928ce1ffa3bcc725218e1cac195809f037a1e3c15481908ee31a0ca33915b0fb91d5615d82bd10651d0615386e08e2707740bd824901da45c236bc67f0dad1c3e3ac91c68de71a5c9aa46f18942129427488568bdb077447145dd83ba076c17282e30cd64d4a1d2cf491db608247ab4307804a076c0f682ff1e910bde11b82f7060e0e9487482390de21404011850f03b600542c38091286e0c548b585dd0bd90bde11c86f105ee1bcc44e42f78472144c0ee85010046143c0ed80151de6180434a833f03260b8c2c3809105ee50da379c7e121d222648c1883c8de31c3c45f86f10a26077428086f3074a180477988a08e1f077415782ad0e17198c37cc195067d1bce41b86f1057e25a2378c1dd24ea0c1c471883711420adc45f46d7a1c64822368c845010a1fa2327d4cf286d17b618a8856874b07741d2430783ba0c1a2eec80908fa217217bc2f711160bfc45042f786220bdc46c45cf83ba421428985010a1e142488288e325e51436345859321f62f4226ec35d07ed0096368802509ba08b411587eb045e200428687e90696173c3fe82ed226e129c3ee450d8a1a1fdc2c981c10046076c00a82f10bda509a26ec4dd016e1b44012850d0046076c00a822f045623cc47285dd0bdb02448b745dd8142164c34581bf0b6e474c89287a701121afc3ac88e101824ba41c7836922ce237226ec6d1004a13742f685dd0d1e486439487a30c9e02747c185910b71193e90c87290f46076c92b807f22de16d22eec025066a17722f6c2cd066a1bc411785ed01421a3c89f808510b5137636880250dae137417685cf045e235226ec0250da21b5c89b822f09ba23541a5864e8de3143411789328daf1a3c28686d7226e486497788cb069624b4253884e8daf143417685cf1196076c36b91d3041a084c77546d783b6082c1088eea8da31374012850d125e08bc4aa822b045a23bc3ff86d105da0bc42e788d08da306f42c981db29c25124a1346aba0923ccc1048f8c8abb5454684855c8d3f1a0ca4246519df609b4752439f91e61a3c4b288d50a02143c2c381db063a216ca1b84b3073d193ea1789548c13182442d896529c62532304c68d0af621844a8815119fd177617685cf0bba211c17e88c28bbb0bc4184884489bb009426e81db0bba19941148197261917b647982f111a917769aa84dc8b9f07740ed82e305ca067c3368f828b2f065c8a64589834608a22afc1bd28b915763fe834b0fd1156e17a946689bb0094116802527f608bc26e450d816616ac7c144dd8a1e14042c48356882f533ca26435783b65132012c025107622241ab831d069621f4012886d082e1a0c0a884ad02aa1f7c2868d090af61372288c34b06391436012886d036620ea1abc023002a20ec286807f01220d5c444450d882e076ca8284171cb1141e9538e5889ff08ec0484357882e0094436868329c621f41a5886b27a20d5c259887e89bb08ec4414417804a21b41858888873f01fc9e840d7896244da012c2370fbe08e4441802510ce077428080230a1e00544448587107602442bd80851c660a7c727402583ba421443c88e3055e0ab4301867103462224442841701ae0094435862f0cfa08e444184f7073e2034266802510d60c9c3e187bd0ed61b849a8859306d2102c43b439f83ba0e7c8828866873f071420b80d7004a21ac1cf8889107618bc0a782370fbe137436a87c709fe13de33f857b0c9113760429487245e1284a36887e873f20ec012886b111218bc442823911061a1420b80d70a02143c2c3857b0c921ef438c923b073e0a7c770439f882e221411c88830d0a035c012886b111218bc2bd86490f7a1c64280850f0b0e00944358023002a20ec91d91b1053e081c1cf8e3281af035c20bc02510d60bf441d40d79076035c444439f846e024206bc02510d60e7c26e880d035e13dc076841701ae1b543e384f509ff08e444144f78bca0774471829710ce0adc43244dd873e179426e44f58cfe550226ed275004a0c7c226c1dd08990e7e2f281dd110a17a4432839f101a11360848296873f0e7c20bc4b3096a21fc5a58872873f06bc442867d004a21ac317814f03ba0a5c07680d70f9243042c0878710e61f4c226402583ba076c1cf831700490e7e4328417073e11365a5887e882f222441d81dd10e650cca6785810116393c1358e28873f222441d834b10fa11342f285e9110a105c1cf444d911220ec1a591f710f9105e36b81dd03b61a5440c862905ca054c1768865050250c21cfc34b10fa1a0425381b50f220dca1a5c16306950dc61d691de86af06cc1798bef0e4a1c640a788890c5e46c41ab8cff041e46b21abc1cb23490d0e2d2822884931944329864e83d306d4259927a82a719ac3318317137a0b9a09cc1e909e20922097c5cd071a14d428f80330686012c0ea826f053e1efc37a86f30de21d0435a87370e1613dc1b8929d00be0d5c96d82490b2e0e7c0508139025e054c38743fd8ade4b021d5ca4b0af6293a1cecc81162612b463a4351a7b60d3e1a8834f071637da1b6c5c120650d66700838f204d0d466f7834f871e0e447fd434d836a06cc0d889d6869707740ed863b05d50ca60d981b10fd50c96259864c860b147c1ac424d837e46ea123c1ff22d5090e2c3944c847b) (ReplayFast.packedGroup 6 0xd2c3fe862d095a45bc8d642a58bba003401180150472024418e834b0e1e21040ed916f054a24dc427868310651c3e012809f108e23ec47581b1010a054425680bf21e6521a152c1db22de00341768025037a2104152815110c21dc4684872b09161c3a420c025013e0034176895110a61b46341882c854b06f4012859b099e0034176832b054a218434187710c5a1cac392928f218e1b840878d750c061de415986d0854b06f4012809f001a0bb419581dd03b6021441683411c761b647258e2f0d120a944b485ed0da1177611c85dc907f15eca13483b804a46e48c886bf11b21e9c3dc48398a4a161a41ac05525f520ce25694569063021c85b482d810a44fa414c0b1005520961849136904705440da94de904314a402183df072e0d9a40fc03f211a33da40ec1b52a05205625f84e9032a483a409c4af2a3d203e0db805b223e518a406cdcb0f7d202e29e94708847108c2eb80ea802f005ca684809802e52d2403c0172949184e00b86128ff7005c9d4460d802e18323fac01723191fc600b943e8fcf005ca1147e3802e2a8a3efc01719611f6e00b92ec8faf005c97e40a5802e0292083c017020d1f4e00b8caa8f9b005c73247c9802e47a22cec0170b391ef600b87cc8cb7005c82e4623802e416a2c7c0170b1d00ae00b802a8a2b005c28a45b18b62196c31142fb85f6426a3c9cd4704651d5600b90750ade52d23a0c5130a02143c28492f28e3b07741448ed88e271c4c489890908de240a389c71308f211b44a1471392b211cc49d46d1801a0bb401281ed114a22fc1a58317108222cc36888a68e07129c5ed41d981a217340ec44c786ba131a368c1b3095a0d041078d088c9f067433582ea8c9319fc8e8455b8d06156a0ebc59503ad18260dd94da8bbb0c8400645998d264d5227fc0b1281113d607394e6891f046487c441f83825312128c11f04a10ede1ee94bc82bb0fb404b406382ba018a1d2c4c3083d0e7e038920a864b168c1db4307802e0874012910a85ef4b1422342e3866a283a16bc1af0fa505660ac91f2815302a437b424d811215f483e421f8d1609320f0c8130eaa22ea0b5c02502af087411f40d58b2a1a2c8e790e4801b00940ee802303a2076c00a82f70f261f2410f816b064a0b8c0488e17091e0a9c1cf83a5090a1a0c3b881ed060e18bc39287271ed63b9471a90c70e321e6c01b8d7523660b5c32487d7109e061c06a81571a020eb40f881e11ee21664006448f85ee0b8c00a802301220c943e48793004a076c24781ed1c6a13d442380850fd513d601281ed0ee21c9486387191aea45b48d9885323c2213a247c7c905c60bdc10f8793004a230c3f486d10d0645f2171c325296205ac10f8793004a0e940f6823b05c50e9642284b311a10e7e42384b311dd0c963e481db2866193a171c21f0f921e4c17b85010a1e076c2c38f790af60e7c4aa416b843e1f243c982f7004a008c0ed801505c6211c42281ed0c5e451c42d816b09fe385a0b5c62f0d0654540b591ac85c70b8c10f87c90f260bdc01281db074a230c0f6814f23663ddc38f871d0e321b5438187bd290e13d43f588f3091e0c921d2c2e30f921e4c01281db22b61c9439390c70e321bec8d983a50bba385c104943309863c322eec0250f26456c39287270e3246cc3cd872b0daa06cc10f87c903ba008c00a82490bca177404886d10e263e8c44545dd8f261f248d68659043e08eca1388d4891f1f240ed80150152542c82b8e370c9d0e96171821f0f920094280850f03b63ddc6ba88cb074a3de410c8587299e44cc36843a5843e1e4c01181db002a15ec70b88d5012238dca8542e385ee1e4c3e4821f05c600944238853108a18b40f6916d02b2451c38f871d0e32216c39187030e4a123c6ba87710736542c42742e3843e1f243c982f7004a076c17188eb119e1a0c0f693a527a2085477242e3843e1f243c982f7004a18b40a882e3118607b48d9871f0e3a1c6436a87230e061ef4a43848f09ea1fac1cd88f32a160c966ba88e485c705443e4879303b61a0c0d9832519fd087e3e4879303b60d2c2ee821f05c622cc42081b3095a538c192d4471a110b8e19281dd03b60b94330834b0f260b8c2509127054f0e9425982a685c707740ed82e30e8201fc192821f0f261a0c0a582e50c560d2c3e48cff0fb608ec30447dba35a07040dc88571012500c15e885c8e831f6c192c21f0f261a0c0ee81db05c6064c17286610c560d2c3e48023002a02443b88e170e4e1e6c32684a109d20c941d2c853094a215a192c64d064a0a9e2568948843f07740ed82e3029617741a587c90f260bdc012832b0046005447588a7108e132c256821f0fd602441948085030638b41528e44843f0bdc0ee81db108e1e4c1a588eb095a132c2ee88a705ca18ac3e487db054e0e943e4879305ee076c10f8f790af608ec479421f85ee00943e487930656077410f823b11e619fc2bd864d1f421d043de42a783ba076c171943300fe0bdc4238793069623ac25685dd114e064c0a582e50cc218ac3e4802506560fb42748f9f1eee3d5447782a7043e1a0495c47db8f92140428781db257a50da3e4c79305ee0c2c18a88468f270bdc47d8793061221823c9c02505ee23ec3c981ed11b2177445f87c9056a22823e4c1dd004a1e4c0f682950bfa23642ee88bf05ee23ec15e89688f27))) (q (q (ReplayFast.packedGroup 6 0x7a078c02503da003417687050e3e024e0f886592351007e00682ed004a0cac0ee81db05a23d1c38f82a303210056049801f004a087411f801f01e21fcc400857b0cfe00942ca80510fc2003417683170fd200540c640f1900215ec33f80250b2a01443f0800d05da087411f83170fd21f7425a818c803f08e400f87f327f6053200fc2390fd60034078801f02ae14443fe4157801a0bb4341878f0e4e1e6c39586d50ffe070402887d5004a07740ed862d243e12942ae859f0f9e192c2bb8215041e173c3ee8ed71dc61f94a3f81e303b1007e02887e104721fac341801f001a0bb40ee91e10fba1dc43fe81b30e561c9c31684ad02a21b543cd817701da0732078c2390fd6007c07887ff23c21f741a087fc81e308e43f583370e561e342a880f10a9e200a078c7ef08f207a43ee409382ae08e40788051003e0034012801501260c5c0ac867f10b623540d88085236645e4a764159804a05640b491e102d6216c46a8955010a46cc8bc912e82d7003417680250b2a15ec8a4818d11a105660128159106605442bd948711aa4d8c3674159801a0bb4012885b02b221120b4c00d05da00944a688cf0b2a15ec0c64093801a227418f883d0cfe15ec1a588331129005601180150122007c280850f094248e415383ad01260fd20abc00d02d6055c0b4831d06960a9a0b4c16b02ae00341768169108e44dc42b4169801a0c741a5870f004a027c00682ed0da1055e078801f00460054048869723c216840ab884711d6054425694870d9e1dcc8aa839b0b2e1bda0abc00d063a0c8417681dd03b606f43418bef0e561c9c36a879b02ae214c042816902aa05ec07681cd029618ac17541cd8c96179414b41698d2e467a0abc1bd001a0bb434b8157233e34220abc1db22dd0536a67800d0a02008c28780150aa20d9c8198511078103c60ed93fb082d0206042921280a3020402840d58c1e18a2028c5010046143c00a80910b0e07740ed805104fe09bc70c8ee3041e3c0a028c05101e2035410380f5841e3d1206ac05103ba3944028826b01aa38aa078c1dd03b63db41358ef081ab008c00a8090816b0bac18f405180a2020613385dc80a3143c98a8023002a02441ab404f832e41ba00fc025003e013c0408051037e1a2c3604051803e01440408937226a4ba405a804f010206fc00f868b099200940ed8d57239a0dcc244848b0a1a01fc8b78369004a165419581dd24b616dc8e087a70c061144947810f05520ac423488ae816b020400f8051009e02d401285950d16479a05ac1bf004a027c35f80bf016a021442740b5837e027c35f80bf01821a2c3c6837328ea1324195913525d201a41e7838f016a114c0c88169097a1dec39d91dd250e035205ac09f0b2a42c43ce90c721ca088c94386a3212102064028051803e013c02880250fba46dc3c587a30f71014602781bf003e1a2c012857b237601fc2d785010a1e076c121404f80a2013c42b801f009e218433f869b039a00341768025224615ec3dc88450f3e0d2c3cd88530de24822028c025003e16bc0ab404f803e013c02887e9004a448c4024051809e007c0d880851075013e00f804f100a06c4012809f0696003417680852372495c35c875312ba23ec49b895123922d2c493404f803e0d2c0128595009e027c8f2404f8cfe003417680250ffa18b4256857b2255007e028804f003e003417680b5010203c44238845226e0d2c153886081e306fc00682ed004a02148dc86bd0f161ca48db921911f50206012809f001a0bb442b88ef105a1a0c4ae4051809e007c00682ed004a0cac3ee87f70faa1ffc3f481b5099e028c2cd834b0ffa05442538081062e20143f091b70d0231c431693ff23ee1e1441195170afe15dc37085e70e3a0e8407a80f10a620142040c00d05da44dc3f5404f809e007c00682ed004a1f743fb87ff036a053c0f694191aea0e6c38287010f1a1d64947871b0eb646a4329862b0c620dcc27087fd0942114c24b84190ff1013e00f8025009e24bc42b81ed036202146ba918f2371013e012809f009e00341768239029a213c04088e4829b0034176802503da54846ba8085218e44f442340b58472013e42d8801003e2554499804f12c90206347882c809f021490a401f8046009410e801d016a0a949f5893312ca200442d81b1004a166c267800d05da007c027894d06962354317814f010a46a49af91b8809f200442d81b1004a027c00682ed0656054431684ad009e23cc341877104621c9408786e10c061de415988b6809f00341768025062e235404291a9216e1c7a00fc9651002216c0d884cf004a027c3ec84d10656144c01380230a1e2274040832d039a1a6c0a688d50c5e053c0278087124207444a681650c7a06ac33c810f0c06064400f871f0cfa0bec4b0948d116d07462609238809f053c0d884cf004a027c00682ed0656074405f86d90d721aec86387190ea643046ba91152476471ca76817303de013c12284ad096a03d4352874d250d05360d88025069625340a884ad010a521c87991b8810322744b2880110b606c4012859b099e1f6400682ed06560c6c479834b0d061dc44a6917d0e561c94393862d095a020404186d50e461d64863879b0dc2192c326814d0f9e45543ad91150a66171caa342a584720a943ee83290fd6201400682ed0046076c00a8091063a) (ReplayFast.packedGroup 6 0x131e0ab93048913055c2ef441582ae1f4a1e0c15720e90eee0ab909881bb055c06e43a182ae1f2a168c1570cf106ae0ab81aa859f183431442a782ae20d41c141d9966e076213bc62120b1078e2eb82ce82b32edc2378bb282af05646c981e302ae0eec66d415783c633a40ac8d9306a6055c676862105a210b413b41579a5a00fc0f18ce90742055c0ac8d930856339c89c87390d96499c15343bb886a078c67483c119d90b460f18ced0742339c2e582d08743078c1d08ce883c70eec6c6813b09ae367c69681e3248d0eee6c681591b2610ac696803102ae135c1dd843523aa055c6b884151a1a1acc3639266882b53e469c42d199aa336c01f848884ef33542f283a10782336c01f91390e6a1e5c398870919a6110c20782d1235609da1e0ccd50a4205646c984370852334c673803b0b96034c1e084150896530c66e43c181a6172c0ab81591b26134426987650eba1b2c3d580f90be2131c55343a187120e841e08cdc8a6330cc2388a688a270fa43ab44d787120e3c1d08d7a89ab0e248ea42778a3e09da244c15719b6416467642d189aa134c66c8d4519cd088e018913921a2088a153c43919a5088e01892b2834f0e3c168419b930625fc237898682ef25cc15a897682af05dc0ab8d1c82ef05dc0ab83bb1a0e09f468e415782ae0a9c33981a70566055c0ac8d93033610ac1338d331a5e341409b826d1a42175c130801b086a349429384d725a2349c30f85128337066c69b82811a09066e13e827f1a35055e33981a705660eec298848903360eec2988d211a6e09ec691826723fa0b6468f80e104c2142c0ab8cf12982088a0cdc1a70336051a289c38b09c30d5c39f84828913099c13f82791ab2359c8fe82d91a9205646c98209040e369c681846987da4a121ddc1590872364a17ac28b02ad09de13b911082f31cec3ae8c22803f007c25984a515b905de13f8d9e82b305dc1e281a70ce605641c4835d0a26122426b82b3009211a40bc843305ea15742bb803f26121cc438484e119ce33641dd8cd68aff0a7c12544e1a51213822bbcd7319b604ec01880608abb1abc35b87090e724c2469c8d4f1ae20eee14f826b04950bd60bb83c51a66349468e92bb19a905e624484d7094205dc0ac835d087a0eec17a845302f111a625084d509a611a2289c51302ee05641ae8389078a128426a84d30baa10fc065801b1b1e135c6b48d0f1aa209b42998d7c89af135426b834a8a6704dc01e90d30e5d14c6137826b1a6d144e1b4848982ee459c0ac44699a8a3e6c21e44538a1653021a5c53b070d0b462258357252649a20acc673034e0acc333815905a2114c1a584890c5217f4234448989120562229c2d102b219cc0d382b30742199c26884d31a4e122431485fd08a63e6c6a8826b27bd12260d384d109aa066c0a38a7e88a719cc0d382b30cce18a42fe843308761222168c15905a204dc09d8cd285a30564696819b09a219cc26a81a7028629fc33386290bfa3684153c27d1a2905660d384d10336134c0ac8143054e28720acc3a11afa19cc0d382b302ee0f143338d3308a618a46d2827f0a420b446b981590a2317048354469871610cc21d8f9b08d23492270c4531a65122e2fe862888a710ec7cd845289133e6c2448d2707163492244c673034e0acc0bb83c508d235a42228d5088d313541c58d391a9e35c414f826b08962e42229c177078a35cc2228d5488a3148c13e82d0888b148c13582d0882f32041548a8687830e3c67143bb89aa134c26b8019003644c41e143a189aa135ca59436b8a8a14521abc44b21210d2e26884d3073a4b6425384a516310c6e018922a82b336646cf86411b1a134426a84d302b232b465984a7165d05660bb835d09a2134c18d8159065331ec2538b188637134426b846d06d6329a17dc47908de31ca17ac1770942530c1f742d1a69e465467b42b1933a265c2528998855311c423d8c72854f33a40998d16854b33dc2919195269d0a8e2c9868b226a42cc2db42a18142164c8c24245a7d22c02121ca41189229ac1628ba08447083c69a41ef84722c020f4d2d7151905de0bb84d109a6076464d8c91095a2c820ecc18d164e129458f418d894e12cc64a41799a96111a0bbc177031a162c0bc41779a7e05da0c6c1d909ae134c0c683bb1b05078e0258d3c83b30f3c67e81d18476025a0e6c01f17b106360c683cf19fa0f1c6b780430a06142c26a84d30476111404a84270032361c86d8d7b039a36320c6c18d0aca360a0e6c4d109aa134c243844b195a12bc654418d82ee05e66cc83cd1b0505de26984d7077a36641ec8cfc82d7298c50882f51425054e0a9928d0562198437c416982d22a7c2378a9682d311c4650415986ba32020abc0e1271505361408133221903c61f18096817742548c0401f95be12b45e64015802a007c40240518dc650e200fc01500a2228400a801f0362218200fc015004a0874006801f11b20d2c18b823f12a221840a88085099623ec012809f001a0bb419580f10176053439586d5032205e40b992e3095604b44ae8927106e1a5ca02414d801a0bb4a3386890a9e25a2078c95110c2054404288fb001a0bb435d86bd21821ca40bc92e328ce12ac4ae8689124e16644b4401f802a007c0a78860803f00940f6809f03b603c46a18025065607740c8810f003e0ab445f401f8542)) (q (ReplayFast.packedGroup 6 0x57c95f492b95ae24ac58b493396a22e0c15c8b48926329cc23a8c4e925f287c23a8b288847108c849492d8a1615bc46b82d0916f163c233459d8b3a22da463d34d118e29a2495c2b915d1185e30b82d08f9f1f3c28a458d8a4a1632494cfe71cb20f5c7e548958cd62252493cde71fc60e3c7eb49258d964cb4882470f85160ab21cec3dd17190ca61ce870f0651248e0e580c88cb7067403e865a91e30c0c56a830b15c90bc6178830915e91aa647886a88ff31a0486744f589ea1fe2490ce67040e3df248fcf8d040e3cca48ec7e72841246e1038f809207240c6e9405d80620172488c911064123ae4758ee091db23b410482131e91240e4818de091ef23dc10482131ee5246618e8321049e0baa48bc9171b8e08346e449178412084c6ec491585b60c72489c28d25a12446145888292173a2c79a82111fcd242671287651cb91c06380831c920f38841098e58866f35d48648336915b22b43f8414d805e0532482cf211e620e3c6e74903840a37b2480c3df0ead23fea1e8f9691f73e3c1028fe691f30d7422448f79dd6083478448f580860d7404c48f38b1e196c46b48ef86f600aa476ced7041a3b6a475cf4b040a3d5a472cf7d1e2a082480848e19bba08246e748dfa12e10dc1fa48d38ade07f2467c8cf11a62bc417f8b0891bb01340258f4e8b9b173479b475b9fde1d6c79e47ad88721eb246dc1fb025216da46ccdd1042a36d2466cc6118ce2c2c2598c61226e30ba153c2e1119a0cbc2ec88cd05be0a9a177c8cf05dd235e29c861c91ab00645f048d385e20c2c57e48d182d62892467c309062a0bf460b48cd83fa07ec28193a2861f232c5428a53057a29a2181c303061e0c4458448cba54a0aec1638bf6919329cca158c548da34a5c3688a5514d51b463688c8c918f11e453b4847908e1fde3fb827f1da5231626b87c0918704dc09d8dbc91830f9c220463d8ac618f245fc3f90982420245dc2d904be142c97348b9856e301245bc5730a2922d60cc81a5027d22ce292888c91630d7422148af94662dec5c148ad80820512435c6870cfa332231ac2eb0c6a21aa454c52709a21802453c4d109a6110a452cdb5149a39da451c1f506392286127831c913b15ec638489b998612cc2528b32913319c4332862880030e4400048978c6a18e400b48798a7652221ddc32f05a20eec43c48958ae6184a449c103005522468228e0307224042447c70d24d1222e335888a90bf217c2db488d8b8e161a170c56f05c1222e2b98618911303943c748858c764cd2287c50f0a02161a094c01902510b8617081fc91070bac18e488187621bda437cbf310de2eda43fc157070921f634d86dc81d703ac015487b8ac621e631a85148c2f472c30b851490ef12cc56c487594920afc5c9487397762a1c15b8bf89003200462a4871935e25c415d89aa909f213c62e485b97d6216c62a486f857231fa436c1bb12ed096e12d82eb10d718e428a484d909a371409b8e0690d3297c6d481371b691b4636882bf17cd186630c86150a29066e4fa819a8adb15b416848678c3a0b42432c5670a29218e1ae858a82530084094486185a20bac244861c90bf0b7c0d545318a6230da42ecbe5057230ea3fcc7f90355216e15f8a7290970c5453c40ff832e068c07f813e9093212c09d88488de30154378485996a60aec51b4857811602244c94855810a2bfa429c1331d5d21468369032909f2fc415f8a78909b04ec0998ed4909736fc09b8de8909304cc765483d9bbe04cc75b472f8e5e20f457f472f86160c2458c4001826a1cbc8688000908f1fdc7524845962a0c2461c484384fa41e23ddc7bb1fd121067eb8de7071a3f2a41ec315187920ee5b18a2d058e2dca41bc8ab282520d6070802a904f031c06281aa9047054431691a6902f40e412f811f0fdd202e2c98d4c900b17f41904803885e1192400c2b917d51ffe1909341052d07860f088f7102e0afc45347fd900e125a0bcc13702f11fe607281288fef09f41408f3681872fb452e80c28fe7313415d8bfc8fdf088415985390aa91fae323864520991fa62908d408fcb163c23247e18b9649823eec6750cd218a23ecc60f26ed1f560ac82328fa7202416747cfa15e0f0a3e5cf31208e09d47de47bb85123b1a3dcce87208a0854798478f8912098238ec71d0f1e39e41038f868f1f082410a8e388ef311d465947719e6a3ccc3238f0882f30a7c3dd40fb900e1272069c0d302da00d40bc86c501f51d663e885bb1a8905663ac81588ecb084c3adc2111d291d6623c847317951d5613e826b1d7d1c7e1da84988e3b387c793820f1dd11c6e7778e27041e3d02387c4b3094a2c42380c15f02b600aa37cc6290c160982378c46117851b8627284e3032a4932368c2bb058e2fea052c0a501911b2e198811b0355041605190ba81ff03fc082830682a7093c18b81528d8343fc2b383f28d7710648da46a58832130c91f46a3897e483c33184e88cf3148c9a74673860e08a22bfc26f0afd199e38487108c97154c5f046318d36450a2f3c0770355177e99c8c630b023212139c52104e6497c3d886ed259d17762ee813b026e36ea2eecea91ba1055e0ab88348bb3055c40545d182ae1d522e7c157240d171e0ab95128b6f055c9d7459782ae53aa2bbc157104d15760ab946e89af055c9dc44d382ae1762268c1570ba1) (ReplayFast.packedGroup 6 0x1704a7a8d7706da44143dc89410dce11e45fd8233056a3122373c85d175d0bce5c782bd173d0b96373893b0a82151c02681990aa2170450781450b8617042df823b002a025c6d892c917e21f041c1807314be0b941f78577085a3bcc17987d517f91b9e026823b002a2fdc2e089068b07160c373493ba72e013248bc88529ea460242bc8571c25212e42589171425212e184884a90e30b6c156417782ee21c2026c5c10a9e08e449d81d1009a0c84483404d845e24ec0e8804d06da20aea7a944c809b24ec2a88547047207440268697105641bc0ca8267045e1b4453d82ad06a24cdc12794b3054a2a2c70d482b809a1a5c8378199032a16fc11c823b002a049c41586d1289a15c41b6493b8de6013242ad263127629a415b8be4892b21544e940b18dee125405883848c13016c0df90a90c11276e61e8a8705762fe249cc93918ad245e1858a249207245c48149459f963f6c1e48fe6809b153c0264095812a4f3c4a2823293234ff44ed8990929f2a0461b48cb810a0b8e1718ae714260afc5834095a7f230ea026c55111961704026822f0472150404a8127129e0d4429f8385003202c45eb916a929f253453d895722d502562e0944d29ea0db41f986d0809b17042df8551119608ec2a38541129e0254812900d1bfe41147988351009a146c94d8ecf041201048388f8a929f08ec46585510b8208bc11c89c110b60c3c6ff8f61208a3cc402d821304123f8c8518f8b14a249cc14f82d91f79025609380150a7e0e14a4e800f012a014c4a7465b855e0ab430c81a30aca196a625c3150612213a611c089011626648518990982f08bca7a4c15988a452c64c4c1394f20b1462e4c098362260a537c1bf036a25b252cc2fd1859294e18a82ff15f524c62568cbc9197170446545318a6224c423d846d14dd24f649d893d12e611ec23682b514b123465548ab508de2aea465c239045e08ec2a7855114fe231c093885b13821a3c465847b08f2224499b8a37042608548be48cb9196294c15e8a84905721e428a86131055167614a929f053512264978b1280a70e14a598053075e1bda1ddd45929650c068228e8707b2410a179c89508c50b9611d8015065e0eec335859d09120b920b5cc1302d611f4180416b82d6234453c82f314cd0c068048300846b0b2c11a81d297fb23fc3ad8bf7828a43f403881c311591a660e28699067d1bc6378840c97e7413c79d82151d252fc62d0823b293a1f025f6d027089640f25f5c267064117460ed85d0914b229410a902c97cf06640d2814685c30cec17082d097b7065c86e4bcb86f6015a43fc53b10fd07de0fb8228978724b40fe4bb3840e377a5c8c619056514fe093837f25fe14fc1594b8d842a39aa599c5ab16652d4e10492991f012d467989045148308247c548ff948223fc10982091ee929065208f3c966702cc1144b2986ba025a52fc0970872297c3e04b0991be0fca485c1f512151c2e231870b08c92bf616885d90c39284650891231415171e30c82ae81eb38ac07a8ef08053159c34a833f0b8e00a42cb4af18a4e1894313888c95d315ec55d4aa78ad615bc1e04aa3950615ec5434a979896311a531c93704c929860b28156813301c404c435f86be023c0234a5f80e60fba52ecccb08ee32ca2fac3150cfe15ec04584b502f61b4c36a87a30bdf1f1c8a244ef8bea13bc2f74a5b8af619fc419437189860dc252ac7290f4626f2449c10b112529361d783ee874303141d042d78af606ec34384b305ae0c543fc878b0cb24c62522c22727612906776820d1e1528b63ed80a893f712b44fd497388da11ec5224311862225cc83149bd8af616d24d5c84d0bba09f41048eb692e7196427b496981ce0ba2464cff11e1609ec79f41678392059a463c8c711911d663ac94f51a1512563ed8404860326f460a830118b9124e249849507e1255628589549213319c617830d161523a64d583848eb71d6c4748908917f22fc1f94283850a0a0a3ddc7bb1e1125264a4897312d1242e183834291d3085c47449079216241c10a82171e1117362e68efa941f385ca1a49bda0122c1a4d5d0eb0bb1265e2d593e692e70f54a27425b811608620adc15b04b5222e338888a92d713e488b493781ca24da2b6d39309a115a62b4856c92d3399c1e7900092cf0b1c9c84965862a0c245d6496381c2505a4b0c69501a9171e19886110b8d257e2588b1892bb19648d646c18a0613ec28586c085ef4dc417b495b8536228414b49598b760c724abd4f507e5255627e858692a7524c1f840d39d9e3a1c817904301a640ea4a8c7db0815253e30c87f49137111c22184bf084d222626c889a863709fc18d486b871e53ea416c309105908c60d982308e3f0694444418d8962063235dc68510d518ce31b86ba82c3058438f412182424f8a031c63300c5060e0d8818291fb06c447e481b9036501a118c4cb04610556184815490a30f14428494da19641122cec23b002a16724a5c2a520191c36677870d049525268188e890796403a4a3c49f085a03ea3fad3870fe925161608a849287321c54382c71879217642e82b52799250664c8bbf05863112415c4d308cd206e9f693ef105611e440d493f858e0af4530485ba5ba216a49ec93d14920ad452d493d85760b045c9493ba4c60ad41608a5292732ad415d8c06926f039c0d549358042))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d6c14d4bcd853e3d8a3a5c6b10e952f167c882091e6d21ee006887a977f30e48518c7c976732048518c3c925b085c6e44925851a18d2247cb1321462bfa122d10522be198c2ed8925067d070e9ca8bb303862f3400688ad028a04245f38bdb091e105487890bd048a08dc5df8389073215141c3949d0cda0ba48fe82ef12592efe11b81c3091e42f412289090e5e070c85e8bcd091e0914484812b1ea23f2c78482231bcd24b67e58f0904d24752478c30311e12426936835090ef21dc496890890ef2f1443b8bbe979b08dc0a2810906412ef67028dcf04ea378a583cbb7173e2ed43818ad687ef130c1da83f68e3f16546b2471d910a0c7a355c95b0641188e11b83208b1308f470d838d0e390d861148b3327a509165d993070386051c08d811d023206940d1862306ba0d849cb81450aa610dc20a948b046e091224cc15b0d55091621b819d086212640d2823b0b12091425486aa848b1aac38f84a305860912311cbb30086070c0a38b07046e2ef4311808d0ead2ef6006844d06412ece0e19421028d242657284b117b112a648484a9177918de91f8e81040218dc24b4b678b2a2072583c43b02891c4e08e87130f1e05843114589a712516c2c4478f865224c463c847319664b1c65444a9895212ac5e644a389b22c1c649424589b2091425884a2883f107c3c749d7883e2d9c0db89d694b306bc60447d18412390a3accd450eb21f42529ca5314b22d0a5d7c3f3206611225b3c41f0f1e29ca59ac2091edd1076010841d116d2cc686b832092cb2ecc6e848f192ca23c2581c471165929b665e8aab26a232a2436ce211d1a0a24707478f837e21b212ec25d0f1d24864908f148ff30c543fc4755a5ee284a328c7550ca1295e52b8a6c93db130c8f649eb93da11bc4f544a992122b7a0eccd6302b7056c0ec8b21167a12a45984947943e48a4511492d895e12d456f48af86960e623f9cf0d04d63e7a232cbaf04f609e47a1407d80fa1192251cb0509462c0a309cb670fe50a8633f82a08837184c20d418da4460a0a0adc18d115d009e013815a8f7713643dd490f8d06520a0fbc0ab03ed20d60ee883490cb076c43248f9802a08ec4874861865e218240bc5d7102d2256403894683070cac0c148678ce22252411c56b12591ef625688228b3b23e453f458992aa4e6434e886688bf2e3c60843078c4224c20e7c58b06ba162c59a829b12aa005408581cf07ca43f46d8933b05360a5407083990a4a2fa454591bf0696049c2ce41cf8b12162c0e7822b17ca0fc20e7cb35052a0a6c2c4858b01c210f408592830bc231341f88db1047e0c1c22f8195039e138c331866105661ef222fd0fd118a2fdc22f839897ef042c99d8bf70cda08a2626c5e1002a15945f4c52506d52cd62c583c507122cd45c7926b18992cd6464894a926324c459d8b43094a2cd22c4c5250b160fb48ec820a84a7094c30c82b30f9a16225b3c2c717d1216642c8b66989f448c57c4c4da0264a6479b4c17a01e4a64799407d833a068c03e4c119f964a647844bfd8b120aca5fdc011256124c649884b3094e33124b4c5651071097e130896904bd2fde1f292c9283d2f96a7a820a88c311840d54a6f826e04ec6e14507837629ba105c20b17ca141a5f8c08913192f9610882051c75082e7108eeb04163c225e1cedd0f7e3c82557c4a3155d2ebe786827f1fe92e3ea8e827b04fe3c225becb3b095632f25bdc1bf26d12c1e25884a3166921ee43d82e895cf2ea41638a4a915f4ef44574a2f8b2616545174909977a128c2588adc891324242448b0f08e22852545c0ad0fb61bda370c88108521b82440c46308ca198c9a34035806a00ec710437da96e1f641be888085ef258c17b4a31815a102a12ec32f04b9252e4a58f30910300ac0568880884f3c240b88e2081c710f40718426915f326c2558cbe888f22bc2238a31146d111e4578b7b16f902ee05d825e81c7038c2234a619916325a1b6c36d0055271e50089c7137124c64988cca938f0ae44e34a3188de11f45184a1b898a111a4a0c033007a36ea49dc47f08e6286a17cd1c505f24fdc58c42f986260be4610492f990a0c3458a4909925e11ec2368a1a91d32aec2598a229053191491547bb8d761a043458ccc815b02b44144617926e165a031c06304b901f603e858e850f198c33586710c2d00e601c8e2085071eec1418f37050e3a92466c9091199167e53581e90b3d127e403849e809b153c02648b5916a2eda178c2f118222c0245acc7f058630da42ec8e90032006c530480193da02145904081837e02022f9c5810be51c7e40082b5058630121b6c62300ad0b9630c915e809b01342e186dd05c90bce42e82f285cb22d44a0893b05ca154411c85c30b8216fc026823b002a051c87885470a8208bc08d871f120e0db454548b5809a0b944a081091169179e03a85e6916b170c2e085bf0476005409f9067116a0474a26892d0a8e15041178515178613440be42f385e608ca49dc93b0b8208e44a083f3182e2a061908a0e928324ec026855105ca08e44a08a80951718d418c4a818476170c2e085bf002a05140a390f1217a151c2a0811b0e3e297c31a831917fa488c3ea494185ca170c2df804d047649f487e813f20ce2502528c0ff0451250608e892d045e4b02373c2091d650b9611c893b06420b921b6c23b012e) (ReplayFast.packedGroup 6 0x7ac0ef4613836206cc2d0ca6b038627522cfc5490fa515660e387c8883f15642a88529083e0d9c0088435291e10bc21d854f0b8208e40a28a7f118e41fc483944d05da18dc368885b166e44da2acc5510a52107c1b38011086a523c217843b0a9e17048b5875b047208bc31b82ed1812051460a93d90b3d107e21a85c107ea1704117882a871b2eac04b434780ce2bc21a2c5c10b16019c1f683c5087210d42e0852723b2516c9cc938907824b342aa838904ce0d143bb892123aa4cc21a2c5dd10d2081c1528852865b249418e432388561392002c00506890c6e28f838c85a70114957429985320b4c78882151fed0b4e10882171e890a667158e9b042639820d2c5a10776548a0ccc4ad0c5a1c9c3cd857b0c99050e5468a91142e25ec52d8a948263067443840cfa5861efa033c067218a34a4067821502610506320831a8263019c67c40cfa5423652066c34700d20a62033cd2900ce050493f8d95120235fc2ac851d19be04c468886130eae0f14667866900fe06941918199065a050c20f813304fa4b3c42180090dc6002c06680cf0e761b6405082d28c27019c0a0927f026234ec05b8d2919be3654688804b0266147445943318c26295c54f41419a5224440988389034a06640a0833119be019c614855106ba162c6ca4c299b120e2469d813b17cf1474922433184ce0cc2488d0c50aa24ab2465c8cb13811d5648893790ea919a6334819920dd0cc6198832d1476154c42a48b384fa0172033c067218a22ca033c07f0262019a1a2d295068908361069440866712441994b359aae282a106c20d04262cd2106cee7041a3c1a47dc8fb1e691b9e76886e71d4919d633a8ea5005e373a170d39f05c12f8e831857b0cfe4382496cdab125a374a378cd7529ba08622dbd4f50b6e234c9cf86f105a12f162bd8c2a8be714743ae87ab0be51f7e14690388be71604a214009a0f2002402e4289851214642e5907b0eba1eac2f947638dd21e5c375803b0512172c3b192b68bdb17b43ef485f8046338a2d6c19f10bd15ae2b585ac95c700cc66b4245838a091220ac1310829275e64a8ae28de319c4378441f93ae136420f4a59836a29620fbc5a503ed2eae11d87b696f704c46694aaf8382136498881c316f500a62b1802884a7077412940b18fb602c240bc527102d014e29d805285c30cb417042d788fa0b5a462c13111890eee29d83ba93f708ec3db90690b0d257e1cd9154927b12fca3647df8c221f7a1b5c54b06d5247e342867f190d24460d781b1036625da444d4b10b151f7653f894a8f6f159c41c44558cfe11521cec52d07391dde6d98ddd040e373a3a0c91f1d1119de5e2904c8ceb00c401d8dc28cdf19bc3438689186d19be63f868f1875146e92e86c289d326c40428ad689370a5c0be9280871b0e3467987b70eed02ee1358fc080c7425405d918100c50e061c084b5095e2c4a1c0c95f19010d86599838106c1102e4448cba865f12cc4fd41e982460ab20eccc29057e2f8a0d4c2f906523fb20d0c1e9095e2aba0b5c3910a3605fa098c07f02d613a409881a124fa19bc1968911065e357c14a82ee82d713a43ee8529086e06940cc81470cd241bc6c4893d09d219bc33b81a9034219d42188467093629fc3a0854506ba0e5c20583bd02d6178c5d5851482d70cbc19682f502d607625d5c66f0cee49f49568bab0ae524f60d28669033219d42a8854f009a362483781470862119c53f48b3809a4ab2274cd89034a19a40cc8675086610e421d846709d235ac69488b304ce17f408491d5071229fa459c1990cd210e427481a50cea10cc2338d8906620cb4459855317ce24f429848b3834a06640a38331065a28ea2dec6770cca19c42de88b299e33e6c37c45ad844e16b242fc19d0342217a230c46105a1037e06f810c887b10f422e80e299db0a7ca6a4ce983920cfa673c26725960a0a22ac5950af61152672c28b055d07ce29981f3049e19c4336938c99c714543e681f699bb04a42f348118d2a2042143c28708c51fe625987f893bf279c4ef846f13c514ce010801103e619ca136c26d01a214ca66dc39123a9336629080312545335e1c894f899ab0874a7a4cd387423732662c3ed1755330e1f3858a91df0f7c839441da6de107447746f183461bc2649cccb23ca2cea429c8531bb5128e2518c92997f4ccc50249cba12a48fc902404f9396013a65ec39b22c532c604f8595101d013e1ba901d009e102a4e5c3750cca19c44e549518bee2542655d387055e175c28a4ca7849e0802650ce0b1c2a0824704427184e2456a64ed42503ad32660eb9129243131360e1823b29512cb637487970be2497c2e58fba80a31bbc028464d8d061932453d0cd2089205625f8419102a13a433593589137229c44d4b0d88ea2cb24c9cb1513262c342af8afe952f2a5c2c08c4c808f0d8c02343a183860e8264bc045191932562b781fe991b14a41b34c0998125332645cf651c06423c79a4bd780e22f5a63cc15b1fc93186a2d91d910f5029e1bd80a698b720ac1fa453da8b614b428791d90c69026e29e809a98af30e458a8c770682321262acf37209a08547464c51878e0a92626c57d18b52df6a658c9f0af63272587cb17161e11dc50a44a389462df2053c58f014d3026a7a916a8bb317641c24bf78b2a06d49104be98476531c11692c097cb)) (q (ReplayFast.packedGroup 6 0x1ff4a4780571439041e28e87e90c82160a02bd39700ae08e419088f11fc5015e02685510a8e015c84b814480af01341b280570a8e15042a885c10476041c1c18019034a02445848144834b15042a88057020e0dfc2a3823b002a106c319804d272e08e41ef90810b822a02083c04d272e15442a3823926da15042a781070faa06941ed83ad0f1e051421d83cc820f08ec00a841b09fe0c941d7810722c2528a02bc3d3032a015a1e9c145009a15442188bdb21e2042402284370a8e425c11c936d0a9e051c365871306b20bca02bc145009a1544084854f0a8e08e49b684312a5e1f5421d8437212e08ec00a819700ae041c0b0878f079b0c8423241d18a8e15441e281d1212e01320e8c1d10b8208e41ad83cc83a30f140e843cf806250ea1e6d44d0ffe241a197ce050c82380a158c2b1065e27f42538a0287670ecc3fe43cb8a3e422a1d1c1830aee008411288b2873b23b4475436f83f651321adc41f0099089611281fa8513417ca3a428586a20c3a13ad4a115e1095610e80250f99060e113939e8007000c0c1420f80061b620c8c0030321078e001865e8313000c3ca418584aa0c820aecc8113c62c4c61b868302ab20b40c38154826b149c2688514819714ec3ec94b280d309f409992d28007362c6958ce102ba000c1c881350309000e6b6815d000601a41c4827480d3000c03484351b2214bc267927f11de032c6cb8d8120ca46620aecd1302ba338409d8189072233820c4cd2b030b1334264873324dd032e0c4800280d72054331828880d3000c0c28d1308720614689806906a6000c26584cd09920f540358d9703c6358414884331a56361433c87310eba10442098cef0b8a032c6a990931f361f7ca39907f247e32a20f1cd9100d20d4c1ea8cfb099613240b8828480d701a41a98d9107aa06146898cfb00061e9439a877f00d635840f184331b09078e0348cfb0f4a1cc43ae8003099613342098cef0196354c0f1820f1a85061600181851b0a10ac67d806906a6132c26483d51b2205b4142c3cd0971061667d80690006525c35387350f4a365c2958285030a0f2c6c085c107c10a1603494970ebe1df41a98cfb099613241ea94991b2101a66b68cfb00d2000c21a839d000610ec6898d911b2e05b41ec84cb099212e400182850ef501a66b68cfb000610ec6898d81086a01a46c84333a62a0d1ca6342898cc221c213ac27519c10a163ae9497031109d6a4f8189885e36120aec003087635b2035c4cb099205c432384ba80070dbc1e78cfb1b3a000c6b6804307d205746c2876d0ebe1d3404c8d4300d64c1c6c0415d86de000c2148d6c80070dbc2508d9d02ba365c28c83cf19f6132c0c48657099234ac01f80031b0a09d484587310e760e8c1098d8107c6124458f8c9119fe435c2d04275800636141e283c91b020ccc1048d42800700fc265876d06b6000c1e282890be636046898275050a01cc8bd8d531ac2070c17a436f9b3a05746cb8d9106de35b41e98481079b1dfc39a818486df36440ae8d971b3a0f3c67d83cd1a2612dc294836e896f0f141ef865c86df41cc1c484cf099a13241cb8d8b19c235e409a836e879b0f3c67d80431b2205746cb8d9d0862361425b83c5079a44b46c0465da5ea36021e7c15d1b2e0854695406980d2133c26583cf292a1d3a2c6c5650b19057634b86a302ba19746ce474f899613241e794988cbb33ec6c08d6d0a3e197234bc6a302ba367467d8d810d2e36442e08cc28d2f132c26483cf0d2e439a351c56529811a5e3a786a70efe1db425c8d8502da10c4689465d87961d4487343d599f636441ea8d6c871b14843b1418f8d2603520aec15d0b82162c1e283e507d6350c6c08d6d00d61cec39881858cf234aa0aed21b175601fc2ba865d099e132c0c2818f0cae1a5c1c683e5081205744f8907d19451a5e117921a82bb51ec5d5815d0b750e8e1e483a282730a7c13581388b43197434b85a1188d1a5e2648c45099a31042658c430d2e20522d0c4cf187e132462284cd1882013c61784cb1886063c2d089d50d4629ac4078b37189116862678c3f099231142668c41009e30bc05b8cf50b42312423f8d8a966f1a4c40a46a38996310c2668c41099231140e3811d0d452c369ce8bc10b022f7257ec9072516082a578d225047d295630586288f7b06c43de469f94aa1a7a553c1b7010a053c17e80bd026605ca531c57b0616509a52bc57b263524ee49d8b0e9447328410782151d3924de49b823e89d313a44d88b9f177253845d849378b5208a22dbcb0d1445019e03385b6924b019c531446180ce1182490c06719b9179e03385e6850f019c14343a180ce0e822ecc0670bb1226e033889a91b7019c46d461780ce185a42ec06710b924460338afc8053019c014487f80ce21fa2e8c0670ba123660338aa69167019c49b488d80ce22322b4c0670ad115b6033856c9047019c41144f580ce13d2454c0671151209e033882682af019c0ab45cf80ce173a2cbc0670b2d15de03385768abb019c2ae44d780ce135a269c06709a5134603384d0898f019c26343c180ce0f0206ec06701b90b4603382d08357019c0d5470382a21c0a438d20f083251420e4c1cb03921a72434cb17183e320c4f3919b16e5214e0428b14908706dc8d1482b838608fa3abca6f27b119a646c8e068c9b06ec0d78b2083bf) (ReplayFast.packedGroup 6 0xd6602b81410aa9077611d81c3011a449c2aa853b03b90536034841324fe14a483989010a26010c02b94610aba1554331853b067605049cb936f029a2fa4a5781dd90362d420a6d33b0f8212749ee829682830234038806d126d01a60a683df24fe14a483989010a26150c0ee80690282206411b869521fa15cc3e940698c3e010c133829700d24dcc40c857300e217b424d4141a4fe144c0ee854300ae14a48398599029a104c480807f01da10c408487fd0fb20eec98882ed02821224298841f08160d6462b441f9a9a4c3c2c9872b0e521b543d18173137a054465241dd8a86015c29490730b32104c176927f0a26009400a81dd089a08dc21893110fb205042988c9d105d053633286710a52015c314938080d319d40348519083e1ec437694391b9e3a940a68f2e883f146427785f10c82172c81e40699c061d84768903f0a4201a2209c529082619c43328057083e4e02232c43102c21f0220fd2710535104e289927f07be104c29d854308ca107c7018f65208a40a4025838f255111963b889051e621884643441f8426379c46e892725523f8a209c0570a2649fc1ef852920e6240413385550c3e166445e829b08621f641dd81410912104c18a8fe7083719047f2441389de105c3d88905124e1bb41098cd91c0503e620286f70776048405640d18a524f548ac8554805f3b447018f651f7e00bc14f813301a203e21f0d2c920e219ca07cc0f907b21b121efd27f1202144c1339035209a412c79b83df0862410424382131fd20a2c7b38fc1053e1c321efc29b24fe2404769829703ba3cdc826851d008619dc03882d903f60894702840900d24104074849b005614fc3f143db87d6162a1ecc6ef0e121724906424b911e092a1eac38f06ad078e38381e283bb07740068015052e188a1e9c1c3002a13e428182e4823f0b6497388bb0a16098c9968013023e209c83843a786ba0bda178c7f7260636ea0fcc20b1756241a0afc8cf11e2057c9bf851503f246fa15dd0490c86412a15ac97309b5086642c8a29169d024e0a781ed012507be2d7857b03be29ac8ad87290f461c9c37d8683062a07bc4bd808528f20864544823f03d62cca0f7c57b03be184c535831503de46b432c917683df128425994af151d077e0ef82b516020aec57581ef16460bc450b82c515b208ac0a98ac515ea448c59342f1856a0e9c58042bb856a2c040ef861f057e0aea0f7c1ef056b077c15e82c705862bac50b8ad9056a0f8459042b583be0ad458e846f066a428c17688ab05e10ad60ef83d5056a077c11c83da874f077c30f841a856b077c15a8b0107a60b1c50b42b58472077c30f82b50577106c50b42b59646077c15d8b21056a265423e83d885770f7c59342b58386285c0ef82c7046e2c020efc1df16020ad450b84130575077e11b8b25056a285c0ef8995083e11ec1d3441f83be015c1ec8b228827077c26c82b5142e1934209841f03be015c591868b046e08ac4ca94d31589107e20982b5142e077c58090a305820bb417888ab15b1104e0ef84d9056a285c3268057164611c423d8b1d161647ec83f8bdf28a60da42078b1f16362c9c0ad862d0b2648dc9ff95010f090ad659294ef03be2c9415a8b010d2a07142098553161611b458e80d52a1210cca8d42b595d64e5c15a8ad883bf015c5928b2119ea2c845928b23132a077c1d3c5531615077e5939403142e435c58083a7158a077c15dc2bb15d5077e58081df05822b621d3d403142e016c86b83a71601077e58088e30482093c57a82f10ab651943928b1b0e32077c599441b883621f4590441b964a071485e8b1d08de104e11c8b23038626541eccd5707b11046237947487c30af4a788aea87bf0f7c02b8b2287bf013c58d90d716020f4c50b857b03720c2c2af8995295e128425f8d09163d0f6e5918b0b07be285c0e1822b132a2b14a3487a10f3a1ed486390e507b607b457a43db87b643a4342831715b22c9c15c85e915d6492c0938b1c87bf08dc115899519622b121edcb2107b6285c32692210b2a0f621edc1c3132a1a1c23c92310f161e8c11c8b2321620f661158ac487a72c041ea8b250a9a0f4a1eacb01057a049c57543d39646500c1e987910e5a070c4ca81bd121e2c9a1e9c1c3132a2c84307911b26ce056a1e6cbb5160e054456b435b8cca19c42454243977615ec5dc422f8d0e146a0e8cdb3071e39d2083cdb71b56084c6d74057809a074408380570a8e15042a885c10a9e08ec00a9097086201143798a7f045e0f7c1e990fd10cd08be08385510a8e425c2e0822f07aa2c220e8c5c1020e01342188437087605068228f31208637fc81d8141208d041e02b854f03a2041c1e6804d0472107c121832112b61b42121c29b0485041e08380570aa2153c11d86f314fe08bc11c812711960d6a1eac3db18b50f4e11d801526ee22dc1d8937708ce068ca5143cd80fe041c02b85470aa2153c11d822f009a08e483986f314fe049c1adc8c710b60c3c4e08a6f08f21a3c51b917d034b0c2c55d41079d9e01342a885c1020e144c3dc41078b8616fc0e885470a82170411d80150b5e06941ad844109a614542ab810720850dfe290805c834b410c9ec804d0a8e170c2df81d10a82170411d80150b5e069421784d30a2a155c083d0451e62041c82341a58a8e01342a8907307be150411d80150a8e))) (q (q (ReplayFast.packedGroup 6 0x8ec2c585250aa60124a588001051a516c1a3808d011e25542878bab065a1a74380888d03d2029c46b4049846e0d1c0af823b0a4a154c2c583eb000211a44b48955063a1a742dd804911190d1e2a98001068e27dc2de823b0a4a20e411b823b2732516c2c58bab29620d7418e89190d3a53f4430888d0516110c22e9166868f27dc11d852527322eac14682371105000611d89690b1600041a38863068a0fc21a3c525175608eca2d800113ee21ec2c583c5071208dc4678165a2ce0e5c22f4001847625a42c583ed07d6023c046800105360a5441a823b0b160f144aa8389073208dc1bd80e30b76233c22f4049887a0e62000c23b068e162c1f694af011a023c4aa850f107225a429282370d3a223447988270be600ac05388d7055a093c11d850f0b160234047802b00920fac1f683c528b60e245d580b7119e059424283b308663b1c01d85fb08a23c2c0008dc88bf737947e48f6f00be1d2c94345f38206039c14945ed8a76122a2e4c5390915170e64182c718710e7e0e1823b073e1b422dfc4b51061153e31d89ec8a8f183c2fe86950c51120624085470a9d16be05d9320803f073400f85ae8b6f25a420245af9aae2d322d6c339047d101620285a31071168643a82328b1b2ba455b4455930a26244ba845512dd000e0a880028b071284a454577a2b61dd48aa456d898652b22b5ca490ac328342598a4e8a5723247988fe31bfe410c823903b006220a2266c71b099a082410a8e408a1348048af44d389a60aca1d8c3b107e50cce2e08332824b04945e543478b820d1a1e7c0110a55032e28480ca844b01d4112403f807e0f3a0e4c23b039115760c985ac8ab716fc2b545558ada1452053c00f014d00a62b080288aa3093c157449b871224220dac1b50ff1108612782ac86e3126c4f34365875a10841d287db15160dc41b2880728b60fba2a7c0851365151e045848081b72574a134081810246dc0c380db0f0d15060429135223a2f420f7c07f197a45520a1c05715222a540f78143151e2a5402b8a91046e15044bd441f862a06d4259857b14ae196485a414383be107c02b858b12f6151c5488a950286025c2bd80850a9b12fc74c4547952a128491c805703de2a4220fc1df152a435c535830d22b6015c54894af033212fc5464133847a04cc20f4541a306077a298c9eb13dd14be03893b6820f041c4968215042237b2295c02100e219ca28ec8f711f5146e290851d2099144e4b38abb0586293a140c28104fe3aaa27fc62111fd13d67ac87bf1ff513ae62c896714960b0c55b44db8b2a027c32480bf0d7e1e9c0eb85b90d0a3172269d1050c2a4992268c1b3037a2632267c4390bf61ecc8528948899b3a641038f98819713e428185c68073080c01c8f14815b0e5c065402d815a00b46e780ad806200dc6d94079815a00ac03c86f68127431c38c8092899717744d58b5310990f961f2858c80f301e40d544c98ba218a2263c6110fe912ee2fb87db078112e636d9118896f524410543e995ce08ca0d4c7e10fd10296052861a822f06a487481c5028e04640a290bf24ea045c08489090faa10ec5c742f9802222b20d4c117038a1a6493a8147217e0464232883924da249c82282131209045e08b82f9038a0cfc330869921d249d40e1814517b643c484f86db1e1612dc17489251f3a09ac35480410122025c03983c525323f3c21d83e9052a12740d444b7a1fa119441c875a822f071485e9397022d126e6438c7f162e460c6414117a1d249d484f81c304561a6424d81172139126e4ef892b10de32d48c182fb10d10be69cb81c505f2051c08bc1c5067e198434c9275033a046c08b82e70db60982003c13b0c420a7c16487110e2e1c2435a800729f11266290827f0c42498466c40a58e721adc571401d8a76026200dc00f003a006c9d580a48923008429982628917149404c40d78612035a240cbf103bd119e557834d16090de605d8f0086470f94853404fa46a013a01ec03f128100ee01e803b2649013e272842b20de198c87a907f0cf6435c191930d09d6013c36880c309020cc2191c32306f24c34275804f0386450c31884e50cc610ac293846720fe08b40ce942100fe50cc24582ed06420cb40f586d101860cc410c857d0de1122e27584e508564c3483f86310386057c36880c305c615f46258fe686470c8c44044818b2627040508755049901ae25f806a88cb140c27d8098823b04748de4463a1d6131a226caa908da2ad220fca2319423aac1038eb888272adc641805b14090f7e49d85b7161d0b4616882dd0aed0f6e1459322873f086417180c316ce216a05dc27f0175065e2c5945b12aa254a0afd28529624a1426285c10a4a161c8ec90d709ca05360cb80fb868608fa04cc0570aa901a60a680c5018e01a41ae823b072e010c04c80fb07b608dc993930728664eac2a281c30a520c7431a8257049e13d4433846308521b842dd849881f705340af94af01f5057e21b829a81f701a447a806f06ba05349838529001a151411b80fb02be31e21acd37f237e0daa0eec88b055d0536594806881a3015c11f4069920201a402b80d1029a2264054414d80d2240402b80d10086005444c80f880d3015c209852920e601a40a6839f0086144c93f866b0cc207749db8359062e435c00c8be10042155436d90eb08ca2f94a7f93d716a1) (ReplayFast.packedGroup 6 0x16b42e389210252135c8b540d3887a4edc06983c5029a10f4217816900ae0134123823f244a10d41fa83c30c6e5132123d0d70456167412340d3887a05a429380d30a2a175c2e3849f045607fca5d944c893f053402683bf8bf228ea069c43d08760534217816900ae013429c85450a6e25ac928843504ce127c13a80cb077e034c21986d111960744a6640d394fe5334069449fa1ae08ac53f8246887b05a402b814d009a149c1a8839901324e0425c85390196435c21e8a7f0bbe4112065c23f061e032c6538bfc887b0f1413390d70fb910ce27184e50cc64fd21e0cf632086409c5f6880c829b015c0a642e7918620f211ec13b047905361e085fd029a05a402682e716f608f409d916a8783150c31381db11b2167a173c757029b01340a682e7046e08b41e0817789b24c444258403193210cc0bb440394f2107c50943c194ea288441284b315710b9e00a85430c4a189c17385690b3d0b9e0a68015093e133c2fe85630782154c0b4804d0a4e0b9c40b84c8878301342b08d5b25ca16545218403144d0b9e0df8169009a149c44b83c10976164421e82e71026128425281430b762a641fa807f0a19158e0a6849f099e17f42a98169009a149c4bc89710a6211b4264897f024e04849f245318af64112267c5fd002a150c313859f029a0134283849f002a13642a981690c4a189c2938569149e132440b8897078212ec21e82e7094216ec50e44c98ca210ec5bd8b09099e050a24fc04d15720534026898501022882219c41f1415100e2a186250c4e2ccc2d584c8829b17f4026814d08662ac455a849f046e260c2018a1e893f0c840a64433a1ae20120bbcab9193a28e20a6c43302ee02dc874849f11b2053491a449f801a150c4044177a1d2150c312804d0a4e17f424f8cab02ed127e2fe90e90aa6013424f817799ea05da24fc8d90a4e1fbc471819d237e205a219c04d156210cc11b822d14e64c445198595109620fc55a4433809a287c5588983156a100c34f8a72880708ac8c38a32879325b459a8a2082d73d347d48fb91f7e012c1e4816a85cf28bc3b740b181661bda026c145009a05a421d81c314bd0136293804d05ce14ec04c81450c4a189c0e18015101217dc21985692a1202c4a59404d85ce051421d804d0806042425c440397b6070c00a852712a20514a778f9b0c4a189c173843b009a100c1a890f10386005429381690a86127c1e0855b0c6a14c42b183f28a6310ec29884cf119914c608b8291063d127e2a181690cda1744a2644038872522a173c1450876100c0a282e70aa642fc21981c5028e04645ed90f10a8a08ac0b480570386005429390fd29ea127c3d684392472137445781df0dee16440ad8bf314c214c46ad8085172e3a62201c14505ce427c7cd90f10a8a05a40e180150a4e18d420181c3078a025c084831f141d100e84f8f9b0386005431a83890256042418f839d041a490448142ef91ba2f9c40f8fd085cf05144738527028a154c17790f10a8a05a402b81c3002a0b9c25081090c0249e485785830d3a056c454839907f20fbc20180730f9d160e0a285530a4e0bbc2c182e685df0a3c96842e78aa6051417382ef08721fca177c1450aa60b9c0b48389025610e46f58f551fe62f9c78642e7a1e2149c084860105de174c173464791fe4b043ad464391fe49cc3ad463b9312280c23e8a088c63282c50f8a192a4225b2309cab514722624a908aa08bf72acc50f8ab5155619f43de45f3858a22e22d4c5c7147500ee01d8ea080c3506c03044f58d5e1ac437786e509ea33dc5e143bd928a0ef449445a7a0a6380a2d2d01100a337bc78a8f591f5200c414f826b00a213d22b1c569101112be1cd82a288af1a042578456889b01fc8bf443f8a9209520ddc1bb08f63e1220bc6530cb216e2206c577282a121c684436592ca36d21a2c417089a0aa43bc427194d209c4532401d8a520e5c00e432f865e3802125c07500f610320cbc695059d05a602b8527066600041a285a5032e158c2c593150aa6092c219815f272e01fc1c482670aea0f1400a80571296305c3ab816906ca2872125c3330ac600042a2819702be154c02b93970b160f142939315064601fc2d28015068a0e2413385750ffa10fc3e0828f064a252c07a8c1702d224c415f84770276092c6fe41978666015c1a285a5000200540cb416982d2261c99989891306107c4b6416982d2288455c8081156105a60b48a1f156a2a6c52c82a082d344842868a1d0c6605a22d2c05710c60cca2b1c33300ae154c96640d38b3a034a287c6f717c20d4460c8c6518c627746178c5f0d0a4bbca404357871e1d0c1ab43d9853e0f6439e44db90ce222c46b44859c9653cc7df445f86ba15b20f7c6d50e4607bc971443d8b4a22642d48808810312cc04041738d1a06f4042930f061220b439581870daa05cc0768144868f169c3ce428d8362021c26d425f8c16178a0b2d15d163104763ff829a81eb3ea48ea8efa814f1d6c97388fe811f413407a82150fa1023623c93c880931fec08e40018092000431140498b7a08ec2929399045a000441c804912aa162c5d5808d18c227ec0c9819f13ee097ca1483a1024e1d64919408d847614942a9858b011a223411b94b10d3902363318ce9000216f411d883900920bbc2c583c507120592024c5630a160f048494001846e)) (q (ReplayFast.packedGroup 6 0x1d4017802300ae0134093832103c20a442fc836b063a02ac31c82df148a07d4023823f11ea031c0628399009e1a7423040ab829a013402b812703c20c842fc836b0522026c0c9819f009e04941a180fb0e020d7c1cf4047808e163c20e80ab06f6117407540ab90060e6204dc5270a8a0cb203ac14d01a6007403b822b005e151411b801502d20e2429389130046015c03a815b015649e41338291062e07ec04d8097078a2d4407a88e504da1b9a04dc077004608ac0a6852700ae08dc00a8075005e15140b480d302b602ac0d0927880eb0534069801d00ee08ac0178545046e005419d90d702d2149c489802300ae013403a85c706d604d40ff85550b22026c0588baf22d502c611b90d705da179403f809707de12842fc83a5267e4cf46ad85a10be617ea03ac23721ae0e2448985e524f20a4418b81fb289a025c6d888af0b4629341e2807f002a0bb425080f1098607742b9862b02c2132c058807508aa47e42fd416183364d0c22392eb0bf60b9c0f681d881a708dc00a802f02d2008c1cc842f02c24edc06980770046053493c822b03430c5c1b7416186c61f92017c0770046015c0a6852728c2119404c84b90a7214ec017823706760c5c231922701a500be03b8057029a12e414882670a4e026429d9461122611942e3833327020bb4026827501860cc4171880b109e15ec017415b8a760dd404c40b181622ae203ac94700e902c651c8ab513122aec554807988de355a03bc0770162053402b815b046e025c1e280230f8201e4232839924f2099c11581690712435c03f804d129630443ab816106ea15b40cd9343088e251c50e831525d62ad20b0c0b1029a056c03b8023046e1f043ab927904ce025c1e28465071201e460882931b624b2411581690a16435c03f800d009a149c45781270c66099450e8c1708560f8c0b081eb06b2136ca4d41618c620c54309415b804602c411581ff02b502c6058815b82d21472058c00d029a013429380b101974b4493c85a8816301dc065854500f20e641c480230a4e015c8ec800d029a013413385f90a2a43fc058822d24e622ac1718c4b128a3042058ca450f824b246d880d1052607d40588265024e0d2a065c0770046291403c8057029a01342938465013212e45f485390a760d44065407980ee01e401193b7029a08b40b488f508ca191a03cc023029a10bc00e800d00ee010c3f28435009a01e4a5788f514fd01e601193b700ef05a448340758792287a011c04d00ea01dc1cc835d0876058411b805700460c943ab8143029a149c21a842f02d601e40b48389012e0c040dd870b122612140d0815b179906ee02b814d009a251c9a1819b010a4fc2011c161046e01dc03a8399085e008c2938287043d058603b8023029a0134293816106d6175c2fc85a882c301e403a804d00ee0e641ae842f087610d41c48057029a149c192816b0eae058414e81a1828606ec0d083c083772ad454d8aab07fe2ac20b5c50300460ee43fe41618662216c06186d10b262074171407980ea013403b839906ba10d402b814d21ae52bc03c81f70866086406182e30da20a344e0407980ee01d41cc8435295e1b8401181d080ef01d4011814d08ca01e486b807702c20d4421a94af03a1058602b814d00f212e486b80750042008c0088527270228c40b48465009a0c3c2e38433049e244c21a84c5097e504c1de8a7a80f3053402b816908ca01e434e833b045604a628e8105a582241a03cc057029a12e413380750042008c0088527270228c40b4809908ca013403c807714fe04142e3824f12260a3c231812906a2504c6f488491e160bbc7a94129802210d4217816106cd0416198885b061e030c2c98f85037614c40e08a7880ef013403a8023029a47ec03b828480f3015c0a684b90a4e026429c84650046013403c8195067e244c18b85c708c6489c0944079829a015c11b822b02d2149c04c853908ca008c026887927e6091a03bc52708ca10bc1434075829a149c29d8077009a008c19285150bae171c03a83be80ef01d40a680570a76149c04c8369003201341a5812700ee08b403c833101860864082885a80f3072c0274077829a015c00c834b024e01d41b4804d06622704061859325d21d4c3ce90630b721a3442740758a4e01340a68057004614ec00e8099071205a4115823700f200641a580ab02d62d442ad807100ee01d42b7875b0b5a0cec230416b83fa04ec19e851d11ca5134489807302d6025c1e283ef04da10e4373433d80e22144360814283fb380c6e7821504124d2c6d940ab8a2a15542e985d706764c5c0fe851c80f3053402b853b046e08ac86b81690a4e026400e8023009a0c941ba85150bae171c0948079013602ac26b90330762112412340ab829a14ec11583250a4e02641ba804d004614542eb85c7025201e42e9816906724c5c0c1851c80f3008c0108019002204d419e807880f7008400c8011047e02ac3398533079e01ec42883f30a1d0746069801102d205340268527043e0f0c0e88b910b8e065448992d1086a0d7445584e514fe029a0e8c0d30022087c1e18057029a0134293849f06d61454465830f0282074474343c38a4e0d9c1b585d70b8e127a10fc16900ae0534026852721ae08ac1238a7f2686066c223859d06d615f421d87570112175c2fc821f0ca22922123c6471226) (ReplayFast.packedGroup 6 0x14200ec02d00a20036006843b086e011400e80531fca3964320927f1fcd014e04d864524fe3a2200ec045086e003403f801d0c8a2f1a00ec43b0039011621b800d08763fa404d927f00a5003621b843b001a49fc02280539fd23a341088f36808b0034022852d06ce0f741e2843124fe014c7f190431d0e40ec817827b02e2121c25e877b0f021cec3d78ceb09da510a029c00d008a14b41b383dd078a10c493f843b00fa09ec31084ef0f5e1ec43c086ed00a633641088db280a73cbc7998f2b084e03f2006c43b001a0076218807c801b10ec006904d04263cda006c00d208a084c798400d8c42011421d8431191a014c0068b8f019213bc3d587b10d421bb466c8f2f1e660f54790801d015a2264a3980cb01f20d144108109084e2b92064cf6504263b7204dc7eb057501f66f38f091fc63fa47f085cb093101d603a8db2806f14a404c402d80a20016002826705220a2c034802d1ec237fc8238fbd1e62418414f8d0101b210c481d402d80fa00dc00e861f086200b404d80c91dba3bec797813b01a103262908b2d03a5026e6eb8de31b9e33b46fe40378136375c6f18df71b9e36cc14f80370f7e05bc948409b8c42418404d8edd1df62414003409b8a42074c37586b5013621ac7ae409b8a42074c37487150dd61ad409d886b19a23eca03ece051ece3f04830829f00fa187c00e902b019e21aa03ec13b01360f62002c045086201f421b843b02020324002801d29de33c434a8320800b0114218807d086e10ec0648bdb0202522c02b81c3002a04ac294836d000a3d8481d8dff208e410c812804b0692172c06f83db0a16034c1c492471e61037e29a81d503860054294829d05ca53bc1e987bf0aae05ac04c86ad0dbe0d7425485eb0945001603e843b17b6070c00a8101008a10c421b80c900ae14a400282e5048a046c28482d901f5001603e843b038600540228431086e032402b812b0a520f6c2e2850b000a38146eb8dfd1bee1884270838901a71b6c0cb8320800b034c06f838f0009037e81584991e4100160028f6709323b72069d04109323cba002c44b0a6a00141ab40c9a91604ac88280c901a6037c6eb8f671e9a3d747af8621071e0d5206fc0df1bfa408c8208fbb071e09bc00340df81be18840688de31f660e3c241873f07a9037e7028fc1034e40aa069c1c3002a00741cb80ad1032226464680f9075e097c00b40d1853e1884137857f0cce0b22064cf612076411c8218fbd04de0a7c3868b93094e2b4203ec0c916f601f2065c543113204841be407d80fa513403e801b086214a406585530a86206446f90ff1d020b6412f40cb8036011406592af0b5d032e00d8233016b188462a407d8036015c2948b3105a616bc8ec8057008a037c218945b00fa206405a407d876e0074245879306ba161403e40c9886201147b0903b0036411c6ff8f3119b21b8c384857f255e3ef204dc0d908624102028c09b1efa015c3db809b1efa3c5480882150426399c7e580c900a243f411680c5018e16942ae8157082901460648fa91e2a014430f801b202609cc76640c981363df400d805120223c5410a8e6704263f2c064901304fe187c29082d9023e4a04145900b03523b32064c8e310224d02028c0c90036404c06585030a760142065c0cb09f6034410e8def1eb2012c78a801b2026336480686e30dde079c278849881a30324808809b1efa3c5496082151ccd01467ac8def1e2a336437186ef2022026c7be8ffb00a233cc10e93610209032e78a8def0036404c04c83891eb2012c954900c8193026c7be80b18ace530204dcf150136404400d85c12026148413f945b0162122c1c48f591bde491409d900c8163026c80885c128b6026c8088f150036404c6f78cd90dd61ad4018861f04fe148429285c103d640342a9813b10d608d47fd8f59066a012c02e80b70b0e034407d8b33276502ae130825d0d22255204dc2091e2901de310813b059101d66e782151c05013625a80da808f0a6c14b8317250100be0e18b1713ce30ec0b98c82805717048ec4029845649d48748029003600bc02b854905360a0c015851d00ae53d402383ef0099011e02b8046805749d42a9869521d200a4446860f0055014e6f3804f9b9e084c70140298036013c14a80290d2a0cfc0c980e102ce43f4408881911320ba42cb40298036013c14a80e1120e00a4a60404fa4ea1a5419f8bfb03262dec02785250b82318457e404fa4ea2dec483404d90ee2c34824402f80361a54874852924ea00342a9802f0862325c167889901aa10dc029852b068a122418a8fe9124e3c246f388dd2551011e250875714962924513871f141900be87480570036154c14d828324ea1a5406a802b8eae28fc5258a490ad60eac15a40278ae20d0a011c271150d006e03b814d0a4e244c02680750036076c0f09387055a193c18e401b803605342938077122601d4017804d00ae032c2fc836b0522011c2a2816905da008c18e809b110a009c0a58193033e04c41a180fb0192030c171821900fe23d42ca85d5094200ac33d869d19fe4c344278a97109a1b5c538402b8186450c6b2885a80370534293807700ea00bc0268057019617e41b580470a8a008c87f831d03ea08fc516801b1046094421081230056508402188ae80371a740e494af261a10d400d88ae808f053429380771226)))) (q (q (q (ReplayFast.packedGroup 6 0x11c437e8c6f23aa049c13380ab017504e606f8553047604e428e81eb045a07e40628bd707fa037c07f8cf5046e006c5c7814d0eae003400e8157029630e20abc23b08f64cdc4488cc90b020a920a5c92f029505360e1823b14ea28d45588a9d066e2ae209cc0df01fe33d411d823703860bb409c801b103205345418a7515625464236913724322a94250872b0c1e21c49cd414d81be08ec00d881905da33d411b81c3029611ec23a8c53195e049ca16414b987231f40dc9137243211c4250872b18de1e343078871190a48dc63b41398aa6037a094c23b0002211207fc0ff047608dc06f8cf516a23cc4a2a8f8b000201ec1028bbf00a20f94234801b205e410c9a48c5081ff006c11680ff24e60b345d590471e6237fc822821319b23d847f186e300960b64377870902723ef207fcbab0f7103ae4708e0281bf08dc07f80df0476070c06180eb02520534a2681db2842052a0a6c23b20e651843f3814b88ca2e42094c38901d60d4c11d81c309d603fc00d839700d201d44838c55283600b43ab8ab7248e188479840eb838608ec06180df01d600e411d812728c21fbca10891d029503ae11d80ff00a203ac0e184eb04ce08b41c4801b025205346e7820925323774a7a90b8829b014426a8edd1e6e02947984129816e322a07fc001047641aa06fc23b045a140427c81c30a5214942a580ff0072030c06f8127289a031c062812927560e146fc414ba756126a094c91d0356245415640dfa9ea2fa41f980de81ff119409440d78b76275c46991ea80f7000493f403585b20e8a005c00b1d0e38846d98391006a088c71740359d0e04ec6d9400b9d0e01ec70781371d0e006c746862100163a2c03d8e0f00363a3471087e910da3a1c3748797071a3a1473384ef0c8210a4744400b80f6383c743801b1d1a38843f486eb0d9221b43cc800b01ee1ba43cb86e30e76148473380350aea1704310823509de17c40d98683061a13cc1db94ab1cfa0ea4053c3c50b1501ee0168e67003a014c483406180c2035c63e406186124f2c0e189e5010e45f45b884d9066a23e40118130806f0cd418a806113ca070c3c18a8319ea177c63181af006e5442030c4ad02a206c4a4388530d9e1b4c3b986bd22a60e6c8dc80bf16e202842048c68806f247c01b867d187608e46414037987a08e464240258046015c41589430072008c01b8685107616541958025024a448c2bd806114d2303c9ae824f18662bfc397860508ee044c16b8c3700f630d431684ad210e062203dc0370c0a245c0b18885081e07aca7a8459093a1da426086fb04b629ea030c0390af6008c01b883b058e0c2c8d08a14806f20ec01c859518762a140dc8a631285009601181250cd600942a880368073015c9f04037907618ac02b80370072170c1638c0f2246250a01ccc3b19062dcc8a38c1e806f29a4541914714c9009601180571055008e2328125043a00bc0118037129e009403d8039014e19c46724025824a008c10e8025049e22ac0f48893014d00e610e802f024a11940118037129e080403d8229014e068c38740378236457c07f84210ce208041144023824a08b4093821d005e099c14e80110032008c936894f02560f4c8af848b006e19c41f0803903fa13d4030407b824a0874011812708ca006c100829506c2094c28b85250a5201ea09fca6912f22a0c53e8aa30abd029e10e8025024a228415782ad052e19c40d185ff0452228c2e34023824a009401781312316049c00c80230ce219b44cb82550566145c0ce822724ee14a448c807b824a0a741ce820d120600cc0ab88dd03ca322437a4023824a08b40fb80190022094409380570ce6008c0ca82b31722198c33585d9049614a42e4807a8047049409f81f30022094433983cf03ee049c2f3814b024a0abc011801b12b5008e120828b00ae20e4053810707be04ec011414b855618642938100827f094408d915f038e19c409f80110bce19ca09fd15f0ce2046c210814b14a104c6092809522be441433886150922156445a402f80ae049426c866f027e049c0a6809503864414120945f005e04c459981eb02b6428c161815882b7274c9e18c3915fe125489d872118da12842588c0f186a1954617413189d20b0c4e98131187105369cb8125029a055e1768836829b1364092812714fe015c5d9848f083e2efa0a5c465040104fe26c866f00ae04945b8883b16c6070c4d1814b28ce428c394813f0f4641fc20b840f08322b0c8ed8b6c82972d8c1848ac2827f2dac5b94125824a0c3a09ac4b50a9904c661884950a1904969cb82f28243196c2b385c6820b099c1908b8e82030c7414a401f8b82006c14b852d0b1647641f581050b160f9c1db852d2732006c14b83eb23b2218c080812104164cbc18f853d0326067409f92390e8208ac19481cd0ad6102c158847b003d0486190820a820b188c10541018ca210ec0028ef281fb154c07a40f98aa6051407ac353003903c60a7819081d70d4c00d814881bf070c819814300ea04ec3dc40d98ece034e152805081a350942da40cf898616ea065c1c3189a15ec49c40c989120d1450e8329096612b423a8ca8815b23448508a5c8137184400d923c80fb2e3c5d64053800214b41ae846b096d0116022801d005a014403e80530876026c20d8fe880fb0d7494240539fce10ec04d4045886e) (ReplayFast.packedGroup 6 0x26e20c0c00112e105e600089ce82ef00044e84173802a14520b8c001131505be000899e82db00044d4416b800226920b4c0011385059e00089f282c700044be4161800226220adc0011401056600089e882af00044f041518002268a0a6c0011389052e00089fe827300044dd412d8002279a094c0011365047e000898c820b00044c140ff8002273207bc001141103c6000898e81df00044b640df8002266a06ec001133103360008a04819700044e440c78002281a062c001134d03060008976816f00044ec40ab80022672054c0011405029e00089f8814700044db40958002260200ac0010029020e00d862880fb0c9c07840618036063a02fc057006d017604e818b1b3501560448456806f000458a89e5190a00dc0408c7c807302dc0438097001500de642803718722c5401c8c77095a015402c8a830fda318a01bc03918ee2c5401b8c8480b306cc1a08577061a0f44684405580aa01646344039990a0174541803918c601f458a8061010e017c61c405d8072318c04184bf09ce502c02e8c388073020c64287ed00c2020c2cc803880c30184041cc7d190a01f40408b1480fb00044f24061962a00dca058c7680ab2c540d784ad02a21a0c186915b00aa1cac4f286bf014223f4741812d0461016602a89e503721a0c19a884517de1cac35f8b150e461e348db8c7d0b7e318c03080c100b2017c04186d5121a0fec8f08c7722aa1034256889f01de0332030c0a1013e31a45b891e10812257c63b405f962a06e43418335108a2fbc395805513ca16fc631913f00be0284634405f83721a0c19a884517de1cac36a8b1518ae478463e84b329da130c32a8c1c80bb018458a4045842608447374001808a014402f805d054a00046e7813b1e61017602e800b008a01441eb807d0002380c09d894c80fb08ec053405f8002017c09d8f310002017c09d827f00f7006c823405f9b9e09fc00d8e0480bb017c6e7805d04ce09f41d08dc280bb017402f807b1b9d017602f805d198a380c2be805480bf000409d805e80f70114069405f80ba0004022805104761d5c79883a10082099c71b902f054a029ca86405d8036028c02e804500a208ec6e78e01054a0f142d383c7214e37ea02ec01b0146017402280510722410c00d80a300ba01140288391208e006c051804500a20174019805f19ee1bac39b839104760f2c1e283c7114e429c817405f808a4cda02ec04500a202dc04a803300ba012c02f86b70d621ce43728cf7060a3cda02ed1d51db9002620f8a108003006c022805100aa070c11d822d046e0024a10807b04ce212c0bb805d063a108405480010156512c03e40ab80aa070c06580d114e5000602a81c3047615d4000906b01a233d453940a9838608ec0d6931121aa222403ec1c3289a01f445f814280fb2144a26407b846e006c02280510386212c082832100b9002602280510036028c004805d046e070c425405d816e3d446f38fe91e12012c28f805c8013006c05181c305da002417a80ed046e08b400d804500a201540e1807b1456284c2ca807d262229cc40e8f85054a373c79b80a51db901f602a81c314f217d4a58814280f708dc0e1807b03664c448a18cf50cc60abc171407b845a01540e180d1193a01f2004c2ed0036028c063807f046e01140288055038608ec01e80090aea000483584690b6a187ca36879f0df6086c291823526220342004c0ab008a014402a80091b9e380c2be84508013006c051807b1e6a0024826407b845a01540e1857b00f628e402a81c30b2a3534512407b846e070c53c40458152011403d80ab8036211c055407b8152031400d822d046e01ec00580550386085410382110b6a1ea439680dd14564c3c50540dd80aa16d43ce90c70016070c2ca81f1013a060449180d114e6284c0b6931a80f709f402a81c300f601a428d8a3d144e4b3c0eb86eb0f521b24396930f01ed031600d8f311e6e188402288471b9e19d40548055016e08dc76e92b502f21acc77d87970d8e1c5427780c501ee0b2c164830d0bc203a40d9829d1e12098406887ff00d245ba062d2ab1e5d002605b8521001102ae05b8dc31d4a3ab4769804b06fd02a6022875680fb15ec51c404580360d4c016801d046e154c054800b008a070c034851300f902a603f8353005a07e2051c1c304ce2dec4234095812a028c03d8bab0eed028e04a8e031b9e028c10a800a8147373c00d8e0504fe380c11d80690486154c9358dfe812b014404a80550476028c1e2857d0b16380a051c2672532373a04ac05100aa028c04a80011c0615f46e7929900ea03ac135811f1bc5025611b80a9038602545d58ddd1b9e1ddc1038b7b018e11a41f28dc328da0c6413e85bb079902a602a81c31c0615f46e7807525322dec13e8dc28147373c6f3805104f2475202ac23b046e037c0e180ff19ea04e40008bab0a9201540fc94210eee0bb43f7813b17ea313453a846d226e0314552405581fe037c11d801b1132150c09c800119ea08dc11681c300f60c8c02880a901562a0c53a8a3515622a741a7838b2a321a3c2cd80a329660e0c02a8401018b183c907840a815703fc06f823b0036226409c8323015201ec0008cf5046e02ac23d834f0a7e3132055c23b018a031c07f875701ba04e403d805100fe037c00d8899000215d467a8237187231f409481b90d1e)) (q (ReplayFast.packedGroup 6 0x2e7c1198087173e11cc3028ad500ae2ea405989bd175902ce3d386bf0f421dac0c981b10b56017404280be810f08cc02b8ba903262d1404f859528d232c43d38a3d0d7e2b540d89221017e2e9c0438150804f015c5d180e9147606b4059840906ee0774013854b02e6096411640e995aa03a4090c0570241057e02b81ac81d303a40a8c7ed174103a656a8193010e0f1407440399742064c01c8ad4825f11bc302845b031600aa091cad502432eb45d48ba72306064a07dc391129903a604b800a81cb02140054089812e022400540598956016201bc4fb006d038e13380e88163435c0034093861a0662032cce725f1014e17e8092807b11e411740378a0608fa009c15f000f004c2e08053006e014c058801b000a004c2a9803d024e17049cb8525250a0d741c483c500ca001c42d406580a60014009801b0aa64e5c942835d2656099c1e280e300ca252a071c01300a6006c2a9928506ba00142e09397024e0824058803d0a4a0e241e2857501c6030c003c33b111a1174221828b000d038e890848d02c605a415f81668163014c8b3928480cb287423e893080a71704a2d801301c602c429294c100a602640d193b300c9038e2e089690b82516c0028013081206b42a3848a80a7006c04c896101f500de1ba85b68027004c002402b85121b0a009c45300a600ac94285c1006e0d7429293892732038c00d80132509038e292835d0216006c2a980e3007a0fb419d828b07320484488401385ee004a01bc05302460c5c19d802b0672217411591af08a6099c94283c5003604bc01b80e5069e001a097cd4505160612072c01b00564a141e2803701c60fb41a880e48247014c014851080a717040d6812300a60874133802b250a0f1409785fd2966054402882a51e423b746e7831b1e6d05462fe835307ce00dc00e93dc825f1a8c20441238aa6014e288801b0b82255434e802b00a618f4091928b0b82516c4aa8525298216f444680fb14a218740cf8919039d048e2e0945b12aa149442f40538b82255402981c30a65014e2e0945b12aa1a74029861d0a4a2232029c42112b6048c111401f83e2007a01ec5c1272e154c0e7402b805600f4942835d0732170402985252731014e1ae85250b82516c9c485870aca0fc48ef81f9070d00ae942803d0a4a1704015945b03ce47b4835801b000a25a4a60849700a6204402381c1086200f424b928509261272015c525007a170428880290a86161c0f3802b0aca443c07d40538aca256201ec4c32509007e557803d048d004e14b8004801b0cec16840058026006c94283c5001a0e240298007000a007a086c6850b65014e006801b250a0f14009838900a6001a074c01b002616ba072c15106ca4a6477d8f251e7e3b7c698812e801b00342f68013250a00dc1e2801b06a2001e2d7805125323bec7988f371b9e001c76e400d8026003401bc353003a007a006c01b001a1a5406a85250a86114c0b98565006e2264057c3bb06a10036292854308a605cc2b280370b82476400980fb035a0c844788409015e00343258840806f17044aa801b0026039411585af0b8200dc292815f23b2004c2ba819117762edc5a3912322422e6c44293de81cb14942a181730b82476400988e301f62f6c42a400d801a007a009c5c1002603944aa826081cb0384009909501ca4a141f3801b0881039600d8962802707bc942810d0026008407280e901c2039c263842311610436292845304c607bc13885c1213e09cc11091ef039e0ce40f785c102be09c4115845304c6476484f827504e608848f7812728b6161c2b281cf265a07dc16980e3094204349c582ed0aea06ac0e8840506d251549a180ad0336111c33f91490b2a16cc36b87a10ed629b213ac1ef250a09c4229826304e608848f78127074d09ce2e091d928b60674155887b06762232138c1ef003609c40a290f122be046c1e9852509a61854190886510f509c62e085530642073a137c4c5086507be00d85c10a2214942c3802b03de088440881a301f507be2e0928512aa425499181859182110a0a8ce6b12363c6209fcb7516de05448c18ac281e703cca3a41038206061206bd4f501ad04c60f787c6807f03fc07b82bf057205849cb8194807b06f406e403b807a00fc01d4015802a04c2000c001027d09b60008cbe84d7000431d425f80020dc20cbc015032d012600a804884bb00042d6425b80021342129c001138d094600a82f88497000429742478002119a122c0010901090e00083e081f7000407d42418002104a11fc015076508ee00088ca82bb00040ae423980021d5211bc01506d5048600a8120846b00044c94231802a225a116c0150b8d073e00081ce84470054449421f8002215a10cc0012591082e00088c484130004283420780022002102c001184507fe00a863483f700044c841f9800236c20fbc0151129066e000819a83e700543e941f180020d3200bc015002d079e00a880683c3005430641dd800251da0edc0150fe1076600089f483af0004a0041d5800227020e8c00127690736000933a8397000499f41c980024bc20e1c0150fad070600087c0837700543e441b3800243f20d7c00120e102460008090812f000404b41ad800208fa0d4c0011309069e00089a0834300044d64195800226fa0c9c001135d064600089b0831f00044da41898002) (ReplayFast.packedGroup 6 0x9c86b80ce807300e44b380cf0b32028a01cc0cf00b208cc01c9403149d00e601c80cf00b208cc349804d00d6283468c9355028501aea0180ce80b30cd4067800500d60164527406b8072033c03580050d1201340de8087141a456c68c8143098a0d748ce83ef14860e6c1d68577148d021e0678005066a01660e3930d010d00e606781d103ee091c0e3930d02d2016401c812080d701ac051c005066a021e478832104fa091404b8e5e80d7033c0358599046501ae19a88f1010e0b1c527804d00d606f406880cf0fda4e72043c06b0d3e0132035c33500d60a1403580a30236033c04394b8814708cc15e823e80d7033c0e8804d00d6139c0aa824722b61cac2df84c502d101ae0e8868300be01340fb805b22ba091a026c0cf21ae009c05181b90272065403581290af2047c0fd804c80d701ac2cc80ce814701ac067818121ae047c0e380270d26065449e9405025d01ae067806b0942028ca458180814701ac25080cf025648e40eb406b8466036c0b28139019e0654115816f0b2a05640928be320c6060431687a101461dac03584bf245a063a0b2c0db05da43a4067415990fa033a06dc139032a009c2bd830b04b6036a0aac1d1061a091a067c0cf027205540e88081048d033e0b28159032a033c9ce416582ca05640ca80cf10ed05960aa8159224206520acc1550af605640b28877224105960aa841f023d05660aa841f023e033e0aa81bf000e033c572857b02ca05d4250815915b60a8422682a282b305540678ae502ca05d4250857b02b2001c32a8ad305fe3f9a0bacae50d1606fc88d8a57239a164c55e914f15b505960678ae50af6055434581bf15ba48dc63891cd02ca23c2067c155010a460c0678bd30e06129c01392eb02e9033e0c4815523060eb40d080cf173906860c481552306466c8a78b4c831305548c180850a1a2f220acc15505da05640c4841f032a0c7c89d84a110ee129c5e986550b762f241cd8540831305640aa8139010207420acc24715ca06240ac82ed02aa15ec638811f2292128456e831f0caa21da0c4c155037e047a0acc11f02aa06fc0ac824715b6164c0c484a114ae2b920c4c155048e2b9418f857b095e16ea0bac22b169905660aa81bf02b105961158abc82b30bb41238add113a2b920aacbd902aa0624013869f03e1055656f822b03e206245a48595013e47945ec407d836201f20a0c01b102104be09480590145049689181a082333a6c7148e951cde36dc13f8cda81fb213c49f8c0c81e705cc04280cc817f2ccc0af407182be01c40a0831d064207fc16e825704aa046204ec281058e09ca04dc1610af606a202bc0250af6017a012c05f02b200ac6408057150e2c6402e8c3d0d1a009427384a102a9003e007801903b5009602e8c3d190e0b0c0128bba810708740af4057805632040958057010643a418b8bbb10e60b1404d8c868107015c0958c3d1286276c1608bbb049e238a02bc12b0056320402b8c3d1286276c1608611271e2eea02bc02b190243a418f822b00ae2dd202ec02b21ae320202bc02b1902056404f90e9062e02fa015c05700562a1c0ac805f00ba2dd409d8d5680bb08ac04e402b80be1a2c0ac8125232603cc6358159013e2dd42d581bf00be490c3c4876b0056027434a80fd18e6020c301805c824b00ac02b8a870552027434a80fd8036035204ec05f0d16056461e816500ae2a1c26c813b0e5e2eca02bc0fd013a128402b84d9028a0ca40848bbb139606cc38e826881fb0274250802b09b2001c1c08c67028a03f41fc409d82b206fc02f90df0f161af43c390c1028a2c64076817480af53bc015cc870056027417d907f083231ec02b8b188057321c5fc82bf057204945438bbb022e07140ac805f05da2c64015913a813b056402f8d5716ea08ac017402b82b206fc26c805f16320ca41c0808518ce0424a8d8c7305f604bc0158369013a02842038c6a80af017c3458159037e129ca83878b0d7a021489d91b90e5e08ac5ba400180ae0002136c05704d9097e02b825e84bb015c12e428980ae1632143c05709d50a1602b83e88503015c5be414180ae0502120c057048109f602b8b0c846b015c11a427b80ae1b6a13ac0570f7509ce02b8a9684e3015c35d40c380ae030a131c05727a9096602b8b968353015c0d4424780ae2b8211fc057172908be02b8a34845b015c54e422980ae2ce2111c0571805083e02b8ab08297015c0a5413980ae04e20fbc057149507c602b8bd483df015c51041e780ae2e1a066c0570199032e02b80ca818f015c06340c580ae03120eec05716b9074602b8bdc839f015c61341c380ae2e020d6c057159506ae02b8aec8347015c556419f80ae33020cdc057198d066602b8c008327015c53a419180ae2caa0c2c057168105ce02b8b3e82d3015c5e0415180ae2ae20a7c057196d051e02b8c0a8247015c666412180ae2f3a08cc57302e5044e3fb82811e8904460228e1c81d336e482682151ba902fe0db8b1918420214193814f041e044c0888c73024e2fe2059d3b30451021e98581c72806051ca7890d72916046421b849b024900e625f948a804f2eb456a819300ae2ea401380a10b264792013c027007216640908ad4804f2e8c0c98233004e2e7c04380b3147a28ec02d8127174a51f423f93510e8a0e4a059c05701662e9498581228167))) (q (q (ReplayFast.packedGroup 6 0x10c1318242805f2ccc00a835103f22f82011c0010026006c011875b0c420a62011c0010046006c0d980948047006c00984ff0ced007e11382d90922080200ac22b0002187c10e802f00460052000c037003e0c849cb80008023004c80c8b8d1e31000601b815f0022000400d8543113200ec05f807f016603541a8884700d2009a01dc0370036007c03a803b05161ffa01dc01b0192000401d8391003e00b40324075804e03442d7403b802601d401b80110192006c0af801f0002004c06a82f100ca009c5cc8069029200ec85c93370026074c3748797054a37d46f98dc109de04dc2bd808881ab070444c83ce81a300dc6bb801e8193004c5a8803701924d0400f40c9803601940d980b780261ee2057c8a50ecd011e054857b029500de023800d00fe006c008869501aa226401b8001045653d40574091862e009a01bc047001a007c19c80110d2a435c07c843b0a52325c9388197086e10c430586110c1e00dc1ed822b0122236c18b80270f9603241bc409180261334064916a808f007c19c80110d2a011c00d806505b208940c188110c2d011e023801100361a54032807f0006226440880690b9d011e00d8011019e007c18b833904ce00040098091008e049c308887f016e162411582e0816f000404b83c501b1011e06780470885024600f80650022033c18b8695033a039c11088990b2d007e00f8011003600a404a889902be02360208242808b004c0228091042e3c6a027c2951de6009a008c04f028a000407a83510022057c0278145000203d40098891266e0854068800a809f0044000804f011a035c02d80b7061603da06bc1a514ed0236009808d0002013c12080d71fcd013e0468de70026013a046c001011a03bc009807500260d4412580ea81df00440af800105da0234120922501de02dc01c81670372164c06b942681df016c53b9465153d035e2bd828900b603da068c1b303822ccc46a408d81a200440af846500320044232801b0002004c51d81d5011a016c07592e7036605f2068c01102be119400c800100260754046805b00e90066093836124da00645c581e8811b075406182ed14ee06f414480d080ff004ca26404980263c2472982151fa1007e0098906802308ac86b801f0022056c06f841f01ed004600090d7003e01842ca809f19261a2c0df8d570c1247342368373094223a449881c5001e06ec0088049011a107c65c4061803e2e0c566841f1711007e0cd80cd02e6020409140178006002a000c01721ae005c012805f003e0004096869f18750006190807f0d260184176801b02be004c9cb810306b6226c08e8069166604cc000407f8a92150c349801b02be040c08581f312160c7200fc01b00ae004c3978f0f1bce3d5c7fb804b25523fba00bc25f01ae006c00b822b0052015c176805f027e1654087807f00060c5c00f802680ff03bc012401f8026044c21b84c3043e046200bc01b01ae12840098017012a015c397807f086e3c3c7ab8ff71bce02fc7e8827f014a06cc94c82051cbd005e12f80d70642015c00f828b0a920bb40af801b09420c74118807f017e07d40f08017085a178a03fc02500be01fc11a401f85da007c0af801b0942017c0328057063a1ffc12b843f14a203440ae87570805035e12f801b00ae009406b80290e5e03f206bc02500be004c1768105045604fc2ca810f01ae03bc001944c821f009402b805f06521b5c63a8b112306055a082c2ed004a015c07ec01f00be004c19790491eca413479a80d1009618fc61b8aff255206d2077c05f2246306c20f8af281b71d5c02c40c197122d0c616919b01ed02460888e5280ff107c0ae406f83aa0cc406182a101f901b62bd80fc80cb0a5c97c802680c7435c0af4059809a050a019c59523222f1483e400d801a2dec0e2820b023600340018027063e006c0c6400d813602c404b804101220a44145800d078a06bc133894b00a207f433b8cdb00660e442e68276803b15ec136400d86a60d7400e400381460c5c10c802700061a54006938b0462016403182eb02824f9437c40638036019202cc317004e0b6c328400d80061a54051831729de071410c8251046207340d7809105d624d49f28a548007006c05183170182009c2d78b7b038a070426b810f00de01b4365809721ae02c40398219004e01fc1ed909500c6176c13d822b22ca1284006859101b6000c15c81ab0332051c02c8222800705cc001812281b70bb406d867f0af616cc3cf86fb0f36086c13f824881b700fc6ad8ccb0572301a001c0cd03ce000c0cf40c181460c5c06080cf908e009a060c0a30182149c48940c181460c5c32880268147028404dc1b30135028600d8094813743a4003851c812b0a0c049c29b004d022e01c8a392322299a044c08903de083c01c808102a102260268143011200e40a88683009a050c04591e1045a028441681ee811701340a181a303de054401c8085068202265a58192810f16fc3d385ee80d7188400d8e9a809b00e41e28088807303bc01c8143012e022c0054039807205840d480c1009a0254077809322b501663168313026239b201cc0ef03522d2c01c8104809b013402c84c1247206a4026805923c2058c2c980ef02c20c5404d80c10472509a02cc04d013605840778143012e4a140458134809b041407781a90073107c0b040278072) (ReplayFast.packedGroup 6 0x6400b82672a6a057c04d8029016200cc5298211042601ac3b24033840605240e986eb0e6e379c02482990c36190a015c27904fe3f4a00cc0a1002f006c00b828b00320ce419d8035002e003400b828b004e038c13f808e8033005c1458320802f006c00b801900a2099c15283c5012d00663fb8019000e286c942401980a2006415280fb23a9006685682a4802f1fdc013400f84ce034a001c0e50006003c00d8553000e152c1c4802d0016005c0678267012e0f14028814507124a642ee8019003f08ac00440198d56006200bc097001a01040e081cd00e601c2005c149012e0f1404a81b3073a240c47f820d009604ec0bf4003810a002c00780970432000c0af85ab16661024212914f011a092c1f185d48007003c001800d28d61d5c0044015845600ba007c00104e20044017809f007602140d891b9002a1ae40298017001d005604281b1002200bc8dc86bd0f16027c000803d236e00aa007c09f0066073a004c037001e154c044803900b200bc00a82090d16355c8e6911b001202b45128a1d010a1a94045400980720224017868b0412473488d8d5700b2460c00489470d4a287200ac0890b2a00e404f8ab50af619fc01c91e3143d003e2a9909f0036003c9cb8027063e0632007c01f028a003484f90bf006e001c007822902e606440d5846f0572009c18b875a801f007c0a2801b001a427c85f8037000e0e2401f800f0246031c0a78147010a11bc74a8e971c6236d415c8519248a3892007c14501da001c18a800f01e64f02007c145003600340768bdb038a003c84f90bf002a032c15c8060802b12cc18a802f013e02140bd802d0d9e22bc00a90c703d653d48a086f6807f007c0a2801b001a00dc003814b033602140168015023253d4010c3f304b1007e01b8007005e165400f8003004200fc59e80a91996027c0d88271049a326c00d802d12ae005201fc003005e16542bd814501da006c01f804302b6072464940438af6001c01685f5002a04644ab8206807f165400380dd167604341a380148043007c0018037005e008485f81c5000e0e242bd909f003600fc7b48e0720a2012c9238f3c807f00fc9cb8027008611bc15c814c8087107c06f403f803615ec3458595000e0e2404f81bf2306113c02a92030dfe077c920835d0376407c1fb830680431a2c0018595217e0714003909f007e008404f81bf049a473488d84a10086327c498854f0375010e2378b2f191e541c26e81bb076a32b2010c0a708de03da00fc02f006e007c010802f217e010c84f804d018211bc01fcd57007d0136597919b014d010e616817700f23092010c02f006e007c02190bf083e2bec57b846f0041010e891802e803f427c85f8007009a007c0bc857b028a003400d8af9010a00b408c401f809a016c0218c0517fe007a030d397004d010e0f6801f0086181c59d405ba72e094a026c0a91966301c615809f022a47c4382807d1679010e8729175236100de01b887d009900de34d8b4b0dba050a017c06302be01fc017806500c100be0348b65006e05ac0e1804305da2b245c281b1010a296c150802f16fe2de48c48b768087010c0348b65006e000c0b580071592021472f831500b5010e0348b65038615ec02d4037a1ae00dc0218039045e28cc51c91831415010e86b80430002154c03040438086435c30f8065272e24ca021c1c5220a046c8af8663067e0c7c1459088806f00dc021805ba1ae2e12021c07f00ca01ba01bc04300fe435c0b581b7006e0bfc040857b0cfe001c3178b8315920214017883305422ddc5bf8b7908be2dbc23f805b00ea13da040c1c30087010c03fc61f0101016e0db867f0c5e016c2da87a10f4e1e743cf86cd0e8e1afc38c879b072a210c05e9255030e01fc26f82d480eb1f143d187c30f6a16c201bc15f00ea2d7c01b90d716b501d603a8b608103154c0004075834e01d45ad8081157d01fe0c580b9027901d686b8b61157e2d5c0ee81a71a3216645ac406f80862e22034c33502bd00de021806516d20b1c01b8a3880cb01940218acf00d228e499487870f16430435e82c5004e0afc5538b5502a62d82034c043272e427c01382b916a901960b680438086031420f817080870204566804300de0194034802680df06b49948411141642fc56340698bd206b43c3878b0f361e8c1884065a72e282c994878b0f4626f40d64043835a1a7c5604037a72e0b0c013402d86a6010c0a2801b005a00dc98f80268087004c1a9801b006e009c0348043005a241a021c04306ba036a021c065000e006c0218001016a02da032d0d70075010e1a98069004e00de01b8b8e807700440af4037805a211a017c67f0af212d40434023813a0162010c0f11aae2afa00fc595065619fc31781e323e1006611c823b00dd004601780010026006c0088015811e18848b540118036000401780150026008407a80110c4203a41c88e71203e085478e4011806e00840848015005e08ac01180010c3e09ec232801f01ea004c3348011007600640ea823b00b63894726804d088900ee00980ae806f008c000861f04f61194010801f003600540138bbd0f960e44016401f8516007a010c0230002187c232801b04f608ac032801f05b2080401080010c3e09ec00d806512b60992017c0230002187c232801b005e06cc97382d900c900be000861f005e)) (q (ReplayFast.packedGroup 5 0x1c2a98036800f002c001812702820762000c00b000e00040018005058a00e415c909f0195001e00c80010022000c00980a9004a2fdc05540038016435c00b8005000e006c001801700130014003c2c5000d000e0058017000a005400482b70016005c00a8009000601fc59d8aef1aae049c581401b800601fc0b94017802e006686b800a802f005c00c80030309006600b800300020064005805d08f22cf200cc017000600446ab8b3c802f000c000801300be005c23c8228802f001400085e900f5004e00280010bd215ec009801b0031003e0098028801b04ac003c01f0015001600590d70016001c00a802d0036003c03f8005002e09d401080090256003400e826a8043000423c8056802f001c0028017008d00360058003000e1d5c23e800d047a07ac0b985950e91005e00580030042002400b40218016000c0038757001a08f40f58cd5167609c411480070b2a4394863879d004216ca00bc017022e287a00bc00b01222cf462782288017005c5f5800a802f018400b802d003600ec2a980e3008600142bd80451825005e0138013005e00b400d8005002e09bc0114027800e00bc01d8083003600b400285450a96005c01e80270082024c0e08906800b00c4014802b000a029400c4027807a08dc01f8027006619ac1568049033a00d4175402f8aa600ea008c011005d002610e8008804f339401340498202009a022c2670a25010e13382868083217c017403f92b6009a01ed18b004d00de13381ca806b07d401740338516009a002c0051e3500c60028ee0805700146e94029800a3cf200cc0051e89005e03680c2801f0014798400b800a0c0c78440058016025c002400b805a002a002c013005a0014856802880170f1400740058026006c01483c5012e00c40058267005a05240e986eb0e6e00a400b802d003200c400582670292074c3748715000a3eb47ad9019203e0a7c03b40198032002c13391d5005a014200cc02d0066006c00c821d0062002c13394390dc61bbc002805107223d840158fbc8033001402783890016057c12e833b062e006403382a6806700b41a8400f801e002a015c04b053e0792014c00b005a003a00cc0510722290200bca930c362532005c027003602ec002c02d000a00441c48019004e004c00d8017001600ca00cc01b002e001400883890026099c8ea800b0069001600c80e1002e00a47cd8037004e0984002802b0a0a142c27e815f032e02640518389110e0a6201bc01900523e6c00b826702be026c05882030292074c37587370eb60a64083861b006b011402440298032005c00d8029004e00140af800d006709fc14c40298036) (ReplayFast.packedGroup 1 0xc002807f00020332002c0050003002400040058016435c000800d0006001401c82b7000e003c2bd800b000603dc0a080fe800f001400180390002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28222 : (runProg 6 (evenMask 217) (s28222,get4 s28222 0) p28222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h78 h82 h84 h86 h88 h92 h104 h106 h108 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4038,(R (R Z7741 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R Z1074 u86 86),Z4899,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2002 u40 40),Z5644,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3013 u126 126),(R (R (R Z6865 u40 40) u68 68) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z249,Z4356,Z249,Z249⟩,⟨(R u28 Z1304 28),Z5017,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R Z2264 u42 42),(R Z5785 u126 126),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3267 63),Z7012,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4560,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1510,(R Z5139 u78 78),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z6094,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3538,(R Z7223 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z728 15),Z4746,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,Z5503,Z1813,Z1813⟩,⟨(R u22 Z2773 22),(R (R Z6603 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3747,(R Z7448 u108 108),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4088,Z7774,(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R Z4918 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2116 106),(R Z5671 u126 126),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u28 Z3087 28),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4418 u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1344 28),(R Z5035 u126 126),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2348,Z5826,Z2348,Z2348⟩,⟨Z3318,(R Z7043 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),Z4610,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R Z5161 u78 78),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2550 49),(R Z6184 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3596,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z749 79),Z4801,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,Z5533,Z1886,Z1886⟩,⟨(R u127 Z2840 127),(R Z6654 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3828,Z7586,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4138 u78 78),(R (R Z7822 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1235,Z4970,Z1235,Z1235⟩,⟨(R (R u106 Z2185 106) u108 108),Z5719,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3194,Z6942,Z3194,Z3194⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4468 u126 126),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u28 Z1406 28),(R Z5091 u78 78),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2376,Z5866,Z2376,Z2376⟩,⟨Z3399,Z7101,Z3399,Z3399⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4684,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1659,(R (R Z5191 u78 78) u126 126),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6310,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3649,(R Z7288 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z768 15),Z4827,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1922,Z5556,Z1922,Z1922⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6738 u68 68),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3875,(R (R Z7617 u40 40) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4186 u78 78) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1285,(R Z4990 u126 126),Z1285,Z1285⟩,⟨Z2235,Z5757,Z2235,Z2235⟩,⟨(R u127 Z3248 127),Z6991,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4518,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,(R Z5112 u78 78),Z1482,Z1482⟩,⟨(R Z2479 u40 40),(R (R (R Z6003 u40 40) u68 68) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3467,(R (R Z7186 u82 82) u83 83),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z659 79),Z4722,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1752 106),(R Z5453 u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2727 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3703,(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),Z3703,Z3703⟩⟩,⟨⟨Z934,Z4863,Z934,Z934⟩,⟨Z1958,Z5587,Z1958,Z1958⟩,⟨(R u113 Z2958 113),(R Z6791 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3994,(R (R Z7712 u40 40) u104 104),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4050 u78 78),Z7746,(R u1 Z9 1)⟩,⟨(R u22 Z1083 22),(R Z4903 u126 126),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2027 u104 104),Z5650,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6884 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4366 u126 126),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1308,Z5021,Z1308,Z1308⟩,⟨Z2303,Z5803,Z2303,Z2303⟩,⟨(R u63 Z3271 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4574,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u22 Z1514 22),(R (R Z5147 u78 78) u126 126),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2533 113),Z6118,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z734 15),(R Z4750 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1818,(R Z5508 u126 126),Z1818,Z1818⟩,⟨(R Z2802 u86 86),(R (R (R Z6634 u40 40) u104 104) u108 108),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3760,Z7460,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4104,(R (R Z7780 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z1181 u83 83),Z4953,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u106 Z2167 106),Z5703,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6915 u82 82),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z335 79),Z4428,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1361,(R Z5046 u126 126),Z1361,Z1361⟩,⟨Z2356,Z5853,Z2356,Z2356⟩,⟨Z3325,(R (R Z7048 u82 82) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z562,(R Z4620 u126 126),Z562,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5179 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3617,(R Z7264 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z754 79),(R Z4812 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,Z5539,Z1896,Z1896⟩,⟨(R u127 Z2850 127),(R Z6713 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3832,(R (R Z7590 u40 40) u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z88,(R Z4148 u78 78),(R (R Z7828 u40 40) u104 104),Z88⟩,⟨Z1257,Z4975,Z1257,Z1257⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨Z3199,Z6962,Z3199,Z3199⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4480,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u28 (R Z1418 u20 20) 28),(R Z5098 u78 78),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5870 u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,Z7122,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4694,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5427,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6348,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3661,(R Z7296 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z792 79),Z4835,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1930,(R Z5565 u126 126),Z1930,Z1930⟩,⟨(R u49 Z2917 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3879,Z7689,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4320,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1289 28),Z5002,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2240 u108 108),Z5765,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3252 127),Z6995,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4532,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,(R Z5117 u78 78),Z1497,Z1497⟩,⟨(R Z2504 u104 104),(R (R Z6012 u68 68) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3493,(R Z7193 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z680,(R Z4730 u126 126),Z680,Z680⟩,⟨Z1765,(R Z5463 u126 126),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6536,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3718,(R (R Z7390 u83 83) u108 108),Z3718,Z3718⟩⟩,⟨⟨(R Z941 u20 20),(R Z4867 u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1968,Z5600,Z1968,Z1968⟩,⟨Z2978,(R (R Z6834 u68 68) u108 108),Z2978,Z2978⟩,⟨Z4002,(R (R Z7717 u40 40) u104 104),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,(R (R Z7752 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u22 Z1093 22),(R Z4909 u78 78),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2104 u42 42),Z5654,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3051 127),Z6895,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4388,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1333,Z5026,Z1333,Z1333⟩,⟨Z2326,Z5807,Z2326,Z2326⟩,⟨(R u127 Z3295 127),Z7026,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4580,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1518 22),(R Z5152 u78 78),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2537 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3581,(R Z7247 u82 82),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z741 15),(R Z4757 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1833,Z5515,Z1833,Z1833⟩,⟨Z2806,(R (R Z6639 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3764,(R (R Z7473 u40 40) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4112,(R (R Z7799 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u88 Z1216 88),Z4960,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2171 106),Z5709,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3140 63),(R (R Z6927 u83 83) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4448,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1390 u92 92),Z5051,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2363,Z5858,Z2363,Z2363⟩,⟨Z3352,Z7073,Z3352,Z3352⟩⟩,⟨⟨(R u28 Z577 28),Z4636,(R u28 Z577 28),(R u28 Z577 28)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5183 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2608 49),(R (R Z6213 u82 82) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3632,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z760 15),Z4816,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,Z5543,Z1901,Z1901⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6721 u68 68),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3849,Z7597,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4168 u78 78),(R Z7848 u108 108),(R u1 Z104 1)⟩,⟨Z1264,Z4980,Z1264,Z1264⟩,⟨Z2197,Z5741,Z2197,Z2197⟩,⟨Z3203,Z6970,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z414 1),Z4498,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1468,(R Z5102 u78 78),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5954 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3452,(R (R Z7156 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z622 15),(R Z4706 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5439,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u84 Z2692 84) 116),Z6416,(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3670,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3670,Z3670⟩⟩,⟨⟨Z811,(R Z4848 u126 126),Z811,Z811⟩,⟨Z1934,Z5579,Z1934,Z1934⟩,⟨(R u113 Z2940 113),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3885,Z7695,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4332,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1293,Z5007,Z1293,Z1293⟩,⟨Z2249,Z5777,Z2249,Z2249⟩,⟨(R u127 Z3257 127),Z7000,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z465,Z4540,Z465,Z465⟩,⟨(R u22 Z1502 22),(R Z5127 u78 78),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2515 49),(R Z6036 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3500,(R Z7201 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z691,Z4737,Z691,Z691⟩,⟨Z1788,Z5470,Z1788,Z1788⟩,⟨(R u113 Z2745 113),Z6548,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3729,Z7436,Z3729,Z3729⟩⟩,⟨⟨Z1049,Z4878,Z1049,Z1049⟩,⟨(R Z1972 u104 104),(R Z5607 u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2989 u42 42),(R (R Z6843 u68 68) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z4012,(R Z7726 u108 108),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4080,(R Z7761 u108 108),(R u65 Z24 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4913 u78 78),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u106 Z2110 106),Z5663,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3062 127),(R Z6904 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4406,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1339 u82 82),Z5031,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2343,Z5812,Z2343,Z2343⟩,⟨(R u127 Z3299 127),Z7032,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4592,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z5156 u78 78) u126 126),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u49 Z2546 49),Z6166,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3589,(R (R Z7252 u82 82) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z745 79),(R Z4764 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5521,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u63 Z2821 63),(R (R Z6648 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3813,Z7484,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4120 u126 126),Z7813,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4965 u126 126),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2181 106),Z5714,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3165 127),Z6937,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z354,Z4460,Z354,Z354⟩,⟨(R u28 Z1398 28),(R Z5055 u126 126),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2370 u42 42),(R Z5862 u126 126),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3392,Z7080,Z3392,Z3392⟩⟩,⟨⟨(R u28 Z582 28),Z4676,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨(R u88 Z1646 88),(R Z5187 u78 78),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6256 u83 83),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3641,(R Z7282 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z764 15),Z4822,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1917,Z5548,Z1917,Z1917⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6730 u68 68),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3866,(R (R Z7605 u40 40) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z146,(R Z4176 u78 78),Z146,Z146⟩,⟨Z1274,Z4985,Z1274,Z1274⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨(R u63 Z3238 63),(R (R Z6985 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4510 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R Z5106 u78 78),Z1478,Z1478⟩,⟨Z2454,(R Z5980 u68 68),Z2454,Z2454⟩,⟨Z3460,(R (R Z7175 u82 82) u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z634 15),Z4714,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1736 u42 42),Z5445,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2706 49),Z6448,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3686,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4857,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1944,(R Z5583 u126 126),Z1944,Z1944⟩,⟨(R u113 Z2952 113),(R Z6782 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3963,Z7704,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4346,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u28 Z1299 28),(R Z5011 u126 126),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2259,Z5781,Z2259,Z2259⟩,⟨(R u127 Z3263 127),Z7007,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4548,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1506,(R Z5134 u78 78),Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,(R Z7219 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z695,Z4741,Z695,Z695⟩,⟨Z1799,Z5484,Z1799,Z1799⟩,⟨Z2767,(R (R Z6575 u40 40) u104 104),Z2767,Z2767⟩,⟨Z3741,Z7442,Z3741,Z3741⟩⟩,⟨⟨Z1069,(R Z4893 u126 126),Z1069,Z1069⟩,⟨(R Z1976 u104 104),(R Z5616 u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u106 Z3001 106),(R Z6854 u68 68),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z4026,Z7733,Z4026,Z4026⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4042,Z7742,(R u1 Z4 1)⟩,⟨Z1075,(R Z4900 u126 126),Z1075,Z1075⟩,⟨Z2015,Z5647,Z2015,Z2015⟩,⟨Z3018,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z258,Z4358,Z258,Z258⟩,⟨Z1305,Z5018,Z1305,Z1305⟩,⟨(R Z2266 u42 42),Z5786,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3268 63),Z7014,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4566,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u22 Z1511 22),(R Z5143 u78 78),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2530 113),Z6100,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3540,(R Z7225 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z729 15),Z4747,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1814,Z5504,Z1814,Z1814⟩,⟨Z2774,(R (R Z6604 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3756,Z7451,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4092,(R (R Z7776 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),(R Z4919 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2119 106),Z5696,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3092 u52 52),(R Z6911 u82 82),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4420 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1349 28),Z5043,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2350,Z5829,Z2350,Z2350⟩,⟨Z3320,(R Z7044 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),Z4612,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,(R Z5162 u78 78),Z1553,Z1553⟩,⟨(R u49 Z2551 49),(R Z6192 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3613,(R Z7259 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z751 79),Z4803,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,Z5534,Z1892,Z1892⟩,⟨(R u127 Z2846 127),Z6669,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3829,Z7587,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4140 u78 78),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u65 Z68 65)⟩,⟨Z1236,Z4971,Z1236,Z1236⟩,⟨(R (R u106 Z2186 106) u108 108),Z5720,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3195,Z6945,Z3195,Z3195⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4470,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u28 Z1407 28),(R Z5092 u78 78),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u106 Z2379 106),(R Z5867 u126 126),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3403,Z7105,Z3403,Z3403⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4686,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5192 u78 78) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R Z6323 u40 40) u104 104),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3651,(R Z7289 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z789 79),Z4830,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1923,Z5557,Z1923,Z1923⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3876,Z7622,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4188 u78 78) u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1286,Z4991,Z1286,Z1286⟩,⟨(R Z2236 u108 108),Z5758,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3249 127),Z6992,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4520,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1494,(R Z5113 u78 78),Z1494,Z1494⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6004 u40 40) u68 68) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3488,(R Z7189 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z660 79),Z4724,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1753 106),Z5454,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2731 113),Z6518,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3704,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3704,Z3704⟩⟩,⟨⟨Z935,Z4864,Z935,Z935⟩,⟨Z1959,Z5594,Z1959,Z1959⟩,⟨Z2961,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2961,Z2961⟩,⟨Z3996,(R (R (R Z7713 u40 40) u104 104) u108 108),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4052 u78 78),(R (R Z7748 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u22 Z1084 22),(R Z4906 u78 78),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2028 u104 104),(R Z5651 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),Z6886,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4374,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1320,Z5023,Z1320,Z1320⟩,⟨Z2304,Z5804,Z2304,Z2304⟩,⟨(R u63 Z3272 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4576,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u22 Z1515 22),(R Z5148 u78 78),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2534 113),Z6126,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3559,(R (R Z7243 u82 82) u108 108),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z735 15),(R Z4753 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1820,Z5509,Z1820,Z1820⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R (R Z6635 u40 40) u104 104) u108 108),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3761,(R (R (R Z7469 u40 40) u104 104) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4106,(R (R Z7781 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4955,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2168 106),(R Z5704 u126 126),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3124,(R Z6916 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),Z4432,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1383,Z5047,Z1383,Z1383⟩,⟨Z2357,Z5855,Z2357,Z2357⟩,⟨Z3327,(R Z7051 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z565,Z4628,Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5180 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3618,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z757 79),Z4813,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,Z5540,Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R (R Z6714 u68 68) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3842,Z7591,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4152 u78 78),(R (R Z7829 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1259,Z4976,Z1259,Z1259⟩,⟨Z2191,(R Z5724 u126 126),Z2191,Z2191⟩,⟨Z3200,(R (R Z6964 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z406,Z4482,Z406,Z406⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z5099 u78 78),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5871 u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R Z7123 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5429,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u84 Z2689 84) 116),Z6406,(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3663,(R Z7305 u83 83),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z793 79),Z4836,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1931,Z5573,Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3880,(R (R Z7690 u40 40) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4322,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1290 28),Z5003,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2241,(R Z5767 u126 126),Z2241,Z2241⟩,⟨(R u127 Z3253 127),(R Z6996 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z455,Z4534,Z455,Z455⟩,⟨Z1499,(R Z5118 u78 78),Z1499,Z1499⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6026 u68 68),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3495,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z688,(R Z4732 u126 126),Z688,Z688⟩,⟨Z1770,Z5467,Z1770,Z1770⟩,⟨(R u113 Z2739 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3719,Z7412,Z3719,Z3719⟩⟩,⟨⟨Z1023,Z4870,Z1023,Z1023⟩,⟨Z1969,Z5604,Z1969,Z1969⟩,⟨Z2980,(R Z6835 u68 68),Z2980,Z2980⟩,⟨Z4006,Z7722,Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R (R Z7753 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u22 Z1094 22),(R Z4910 u78 78),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2105 u42 42),Z5659,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6896 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z295 u78 78),Z4400,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5027,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2328,Z5809,Z2328,Z2328⟩,⟨(R u127 Z3296 127),(R Z7027 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4582,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1519,(R Z5153 u78 78),Z1519,Z1519⟩,⟨(R u113 Z2538 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3582,(R Z7248 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z742 79),(R Z4758 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5517,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u63 Z2814 63),(R (R Z6640 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3767,Z7477,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R (R Z7801 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u88 Z1217 88),Z4962,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2172 106),Z5711,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3162 127),(R Z6930 u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4450,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5052,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2364,(R Z5859 u126 126),Z2364,Z2364⟩,⟨Z3355,(R (R Z7075 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u28 Z579 28),Z4638,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5184 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3633,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z761 15),Z4817,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1905,Z5545,Z1905,Z1905⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R (R Z6724 u40 40) u68 68) u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3854,(R (R Z7598 u40 40) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4170 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1265,Z4981,Z1265,Z1265⟩,⟨Z2198,Z5747,Z2198,Z2198⟩,⟨(R u63 Z3232 63),Z6982,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1469,(R Z5103 u78 78),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5960 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3455,(R (R Z7157 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z630 15),(R Z4708 u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2693 84) 116),(R (R Z6423 u40 40) u104 104),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3680,(R (R Z7348 u83 83) u108 108),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4849,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1941,(R Z5580 u126 126),Z1941,Z1941⟩,⟨(R u113 Z2943 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3886,Z7696,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4334,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1296,Z5008,Z1296,Z1296⟩,⟨Z2250,(R Z5778 u126 126),Z2250,Z2250⟩,⟨(R u127 Z3258 127),Z7001,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z471,Z4542,Z471,Z471⟩,⟨Z1503,(R Z5128 u78 78),Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z6042,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3503,(R Z7216 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z692,Z4738,Z692,Z692⟩,⟨Z1789,Z5471,Z1789,Z1789⟩,⟨Z2750,(R Z6552 u108 108),Z2750,Z2750⟩,⟨Z3733,(R (R Z7437 u40 40) u104 104),Z3733,Z3733⟩⟩,⟨⟨Z1063,Z4881,Z1063,Z1063⟩,⟨(R Z1973 u104 104),Z5613,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2990 u42 42),(R Z6846 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z4014,Z7728,Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R Z7762 u108 108),(R u65 Z25 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4915 u78 78),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u106 Z2112 106),Z5668,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3063 127),(R Z6906 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4408,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5032,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2344,(R Z5813 u126 126),Z2344,Z2344⟩,⟨(R u127 Z3300 127),Z7036,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4600,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1549 u78 78) u126 126),(R Z5157 u78 78),(R (R Z1549 u78 78) u126 126),(R (R Z1549 u78 78) u126 126)⟩,⟨(R u49 Z2547 49),Z6168,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3591,(R Z7255 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z746 79),(R Z4766 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5522,Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R Z6650 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3823,(R (R Z7581 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4130 u78 78),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4966,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2182 106),Z5715,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3166 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4462,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u28 Z1400 28),(R Z5056 u126 126),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2372,Z5863,Z2372,Z2372⟩,⟨Z3393,Z7097,Z3393,Z3393⟩⟩,⟨⟨(R u28 Z585 28),Z4678,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u88 Z1647 88),(R Z5188 u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3642,(R (R Z7283 u82 82) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z765 15),Z4823,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1918,(R Z5550 u126 126),Z1918,Z1918⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R Z6731 u68 68) u82 82),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3868,(R (R Z7612 u40 40) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z159,(R Z4178 u78 78),Z159,Z159⟩,⟨Z1280,Z4987,Z1280,Z1280⟩,⟨Z2214,(R Z5751 u126 126),Z2214,Z2214⟩,⟨(R u63 Z3241 63),Z6986,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z429,(R Z4512 u126 126),Z429,Z429⟩,⟨Z1479,(R Z5107 u78 78),Z1479,Z1479⟩,⟨(R Z2475 u40 40),(R Z5992 u68 68),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3462,(R (R Z7177 u82 82) u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z656 79),Z4716,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1737 u42 42),Z5450,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2712 49),Z6494,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3688,(R Z7360 u83 83),Z3688,Z3688⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4858 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1955,Z5584,Z1955,Z1955⟩,⟨(R u113 Z2953 113),(R Z6783 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3976,(R (R Z7705 u40 40) u104 104),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4348,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1301 28),Z5012,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2260,(R Z5782 u126 126),Z2260,Z2260⟩,⟨Z3264,Z7008,Z3264,Z3264⟩⟩,⟨⟨(R Z484 u42 42),(R Z4550 u126 126),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1507,(R Z5136 u78 78),Z1507,Z1507⟩,⟨(R u113 Z2526 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3528,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z696,Z4742,Z696,Z696⟩,⟨Z1800,Z5495,Z1800,Z1800⟩,⟨(R u22 Z2768 22),(R (R Z6576 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3742,Z7444,Z3742,Z3742⟩⟩,⟨⟨(R Z1070 u86 86),Z4894,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z5623,Z1977,Z1977⟩,⟨(R u106 Z3005 106),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z4028,(R (R Z7734 u40 40) u104 104),Z4028,Z4028⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4046 u126 126),(R Z7743 u108 108),(R u1 Z5 1)⟩,⟨(R u22 Z1081 22),Z4901,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2024 u104 104),Z5648,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3024 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u22 Z261 22),Z4362,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1306,Z5019,Z1306,Z1306⟩,⟨Z2295,(R Z5787 u126 126),Z2295,Z2295⟩,⟨(R u63 Z3269 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z499,Z4568,Z499,Z499⟩,⟨Z1512,(R Z5144 u78 78),Z1512,Z1512⟩,⟨(R u113 Z2531 113),(R Z6104 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3542,(R Z7226 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z730 15),Z4748,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1815,(R Z5505 u126 126),Z1815,Z1815⟩,⟨(R Z2800 u126 126),(R (R Z6631 u40 40) u104 104),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3758,(R (R Z7454 u40 40) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4098,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u65 Z30 65)⟩,⟨(R u88 Z1158 88),(R (R Z4920 u78 78) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2128,(R Z5697 u126 126),Z2128,Z2128⟩,⟨(R u116 Z3099 116),(R (R Z6912 u82 82) u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z328 79),Z4422,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1355,Z5044,Z1355,Z1355⟩,⟨Z2351,(R Z5831 u126 126),Z2351,Z2351⟩,⟨Z3321,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z556 79),Z4616,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5163 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6196 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3614,(R (R Z7260 u82 82) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z752 79),Z4809,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,Z5536,Z1893,Z1893⟩,⟨(R u127 Z2847 127),(R Z6688 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3830,Z7588,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u78 78),(R (R (R Z7825 u40 40) u104 104) u108 108),(R u65 Z70 65)⟩,⟨Z1241,Z4973,Z1241,Z1241⟩,⟨(R u106 Z2187 106),Z5721,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3196,Z6960,Z3196,Z3196⟩⟩,⟨⟨(R u88 Z382 88),Z4472,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u28 Z1410 28),(R Z5093 u78 78),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u106 Z2385 106),(R Z5868 u126 126),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3412,Z7119,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4688,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6330 u108 108),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3652,(R Z7292 u82 82),Z3652,Z3652⟩⟩,⟨⟨(R u79 Z790 79),Z4832,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1924,(R Z5558 u126 126),Z1924,Z1924⟩,⟨Z2912,(R Z6746 u68 68),Z2912,Z2912⟩,⟨Z3877,Z7632,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4314,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1287,Z4992,Z1287,Z1287⟩,⟨(R Z2237 u108 108),Z5759,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3250 127),Z6993,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4522,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1495,(R (R Z5114 u78 78) u126 126),Z1495,Z1495⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6006 u68 68),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3489,(R Z7191 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z669 u78 78),(R Z4726 u126 126),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u106 Z1756 106),Z5460,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2732 113),Z6530,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3706,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3706,Z3706⟩⟩,⟨⟨(R Z938 u20 20),Z4865,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1960,Z5598,Z1960,Z1960⟩,⟨Z2965,(R Z6829 u68 68),Z2965,Z2965⟩,⟨Z3998,(R (R Z7714 u40 40) u104 104),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4062,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u1 Z18 1)⟩,⟨(R u22 Z1085 22),(R Z4907 u78 78),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2029,(R Z5652 u126 126),Z2029,Z2029⟩,⟨(R u127 Z3049 127),Z6892,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z277,Z4380,Z277,Z277⟩,⟨Z1321,Z5024,Z1321,Z1321⟩,⟨Z2318,Z5805,Z2318,Z2318⟩,⟨(R u63 Z3273 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z506 u78 78),Z4577,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1516,(R Z5149 u78 78),Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6132,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3560,(R Z7244 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z738 15),(R Z4754 u78 78),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1822,Z5510,Z1822,Z1822⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R (R Z6636 u40 40) u104 104) u108 108),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3762,(R (R Z7470 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4108,(R Z7789 u108 108),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4956,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2169 106),(R Z5707 u126 126),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3127 63),(R Z6921 u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4436,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5048,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2358,(R Z5856 u126 126),Z2358,Z2358⟩,⟨Z3328,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z567,Z4630,Z567,Z567⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5181 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3619,(R Z7266 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z758,Z4814,Z758,Z758⟩,⟨Z1899,(R Z5541 u126 126),Z1899,Z1899⟩,⟨Z2855,(R Z6716 u68 68),Z2855,Z2855⟩,⟨Z3847,Z7595,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4156 u78 78),(R (R Z7832 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1260,Z4977,Z1260,Z1260⟩,⟨Z2192,Z5730,Z2192,Z2192⟩,⟨Z3201,(R Z6966 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z408 1),Z4492,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,(R Z5100 u78 78),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5872 u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,(R (R Z7130 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z619 15),Z4698,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5430 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2690 116),Z6410,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3665,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z794 79),(R Z4837 u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1932,Z5577,Z1932,Z1932⟩,⟨(R u49 Z2921 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3881,Z7691,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4326,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1291 28),Z5004,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2247,Z5775,Z2247,Z2247⟩,⟨(R u127 Z3254 127),Z6997,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z459,Z4536,Z459,Z459⟩,⟨Z1500,(R Z5124 u78 78),Z1500,Z1500⟩,⟨(R u49 Z2510 49),(R Z6028 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,(R (R Z7197 u82 82) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z689,(R Z4733 u78 78),Z689,Z689⟩,⟨Z1783,Z5468,Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3725,Z7422,Z3725,Z3725⟩⟩,⟨⟨(R u22 Z1025 22),Z4872,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1970,Z5605,Z1970,Z1970⟩,⟨(R Z2986 u42 42),(R Z6837 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z4008,(R Z7723 u108 108),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R Z7754 u108 108),(R u65 Z22 65)⟩,⟨(R u22 Z1095 22),(R Z4911 u78 78),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2107 u42 42),Z5661,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),Z6899,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4402,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5028 u126 126),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2339,(R Z5810 u126 126),Z2339,Z2339⟩,⟨(R u127 Z3297 127),(R Z7029 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4584,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1520 22),(R Z5154 u78 78),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2540 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3585,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z743 79),(R Z4759 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5518,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u63 Z2815 63),(R (R Z6646 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3773,Z7478,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,(R (R Z7802 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u88 Z1218 88),Z4963,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2179 106),Z5712,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3163 127),Z6935,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,Z4456,Z349,Z349⟩,⟨(R u28 Z1395 28),(R Z5053 u126 126),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2368,Z5860,Z2368,Z2368⟩,⟨Z3357,Z7076,Z3357,Z3357⟩⟩,⟨⟨Z580,Z4644,Z580,Z580⟩,⟨Z1606,(R Z5185 u78 78),Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R Z6228 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3637,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z762 15),Z4820,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1906,Z5546,Z1906,Z1906⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R Z6726 u68 68) u108 108),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3860,Z7599,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4172 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1267,Z4982,Z1267,Z1267⟩,⟨Z2199,Z5748,Z2199,Z2199⟩,⟨(R u63 Z3234 63),Z6983,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4502,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1470,(R Z5104 u78 78),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5964 u68 68) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3456,(R Z7165 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z631 15),Z4710,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1734 u42 42),(R Z5442 u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2694 116),(R Z6432 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3682,(R Z7349 u83 83),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4850,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1942,Z5581,Z1942,Z1942⟩,⟨(R u113 Z2946 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3895,Z7697,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4336,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1297,Z5009,Z1297,Z1297⟩,⟨Z2251,Z5779,Z2251,Z2251⟩,⟨(R u127 Z3259 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z476,Z4544,Z476,Z476⟩,⟨Z1504,(R Z5129 u78 78),Z1504,Z1504⟩,⟨(R u49 Z2520 49),Z6058,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3505,(R Z7217 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z693,Z4739,Z693,Z693⟩,⟨Z1796,(R Z5472 u126 126),Z1796,Z1796⟩,⟨Z2753,Z6562,Z2753,Z2753⟩,⟨Z3735,(R Z7439 u108 108),Z3735,Z3735⟩⟩,⟨⟨Z1064,Z4890,Z1064,Z1064⟩,⟨(R Z1974 u104 104),Z5614,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2991 u42 42),(R Z6847 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z4016,Z7729,Z4016,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,Z7764,(R u65 Z26 65)⟩,⟨Z1129,(R Z4916 u78 78),Z1129,Z1129⟩,⟨(R u106 Z2113 106),Z5669,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3068,(R Z6907 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z300,Z4410,Z300,Z300⟩,⟨Z1341,Z5033,Z1341,Z1341⟩,⟨Z2345,Z5814,Z2345,Z2345⟩,⟨(R Z3316 u126 126),(R Z7038 u82 82),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z545 79),Z4604,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R Z5159 u78 78),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2548 49),(R (R Z6172 u82 82) u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3594,(R Z7256 u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4767 u78 78) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,(R Z5531 u126 126),Z1873,Z1873⟩,⟨(R u127 Z2834 127),(R (R Z6651 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3826,(R Z7583 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4134 u78 78),(R (R Z7819 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u88 Z1228 88),Z4968,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5716 u126 126),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3175 u126 126),Z6940,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4464,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 Z1401 28),(R Z5088 u78 78),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2373 u42 42),Z5864,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3395,Z7098,Z3395,Z3395⟩⟩,⟨⟨Z587,Z4680,Z587,Z587⟩,⟨(R u88 Z1652 88),(R (R Z5189 u78 78) u126 126),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2632 113),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3644,(R (R Z7285 u82 82) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z766 15),Z4824,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1919,Z5554,Z1919,Z1919⟩,⟨(R u116 Z2886 116),(R Z6733 u68 68),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3873,(R (R (R Z7613 u40 40) u104 104) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4182 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1282,Z4988,Z1282,Z1282⟩,⟨Z2229,(R Z5752 u126 126),Z2229,Z2229⟩,⟨(R u63 Z3244 63),(R Z6987 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4514,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1480,(R Z5110 u78 78),Z1480,Z1480⟩,⟨Z2477,(R Z5996 u68 68),Z2477,Z2477⟩,⟨Z3464,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z657 79),(R Z4718 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1749 106),Z5451,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2717 49),Z6497,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3697,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4859,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1956,(R Z5585 u126 126),Z1956,Z1956⟩,⟨(R u113 Z2955 113),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z3978 u78 78),Z7706,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨Z244,Z4350,Z244,Z244⟩,⟨(R u28 Z1302 28),Z5013,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2261,Z5783,Z2261,Z2261⟩,⟨(R u63 Z3265 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4552 u126 126),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u22 Z1508 22),(R (R Z5137 u78 78) u126 126),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2527 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3531,(R Z7221 u82 82),Z3531,Z3531⟩⟩,⟨⟨Z697,Z4743,Z697,Z697⟩,⟨Z1809,Z5497,Z1809,Z1809⟩,⟨(R u22 Z2769 22),(R Z6584 u108 108),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3745,(R (R Z7446 u40 40) u104 104),Z3745,Z3745⟩⟩,⟨⟨(R Z1071 u86 86),(R Z4897 u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1990,Z5630,Z1990,Z1990⟩,⟨(R u106 Z3007 106),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z4030,(R Z7736 u108 108),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4048 u126 126),Z7744,(R u1 Z6 1)⟩,⟨(R u22 Z1082 22),(R Z4902 u126 126),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2025 u104 104),(R Z5649 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z262,Z4364,Z262,Z262⟩,⟨Z1307,(R Z5020 u126 126),Z1307,Z1307⟩,⟨Z2300,(R Z5788 u126 126),Z2300,Z2300⟩,⟨(R u63 Z3270 63),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4572,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1513,(R Z5146 u78 78),Z1513,Z1513⟩,⟨(R u113 Z2532 113),(R Z6108 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3543,(R Z7238 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z732 15),Z4749,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,Z5506,Z1817,Z1817⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z6632 u40 40) u104 104),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3759,Z7459,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R (R Z7778 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u88 Z1159 88),Z4952,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,Z5702,Z2135,Z2135⟩,⟨(R u116 Z3108 116),(R Z6913 u82 82),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z331 79),Z4426,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,Z5045,Z1356,Z1356⟩,⟨Z2352,(R Z5834 u126 126),Z2352,Z2352⟩,⟨Z3324,(R Z7047 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z557 79),(R Z4618 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5164 u78 78) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6200 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3615,(R Z7263 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z753 79),Z4810,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,Z5538,Z1894,Z1894⟩,⟨(R u127 Z2849 127),Z6712,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3831,Z7589,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4146 u78 78),(R (R (R Z7826 u40 40) u104 104) u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨Z1248,Z4974,Z1248,Z1248⟩,⟨(R (R u106 Z2188 106) u108 108),Z5722,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3197,Z6961,Z3197,Z3197⟩⟩,⟨⟨(R u88 Z393 88),Z4476,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u28 Z1413 28),(R Z5096 u78 78),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2398 u78 78) u126 126),Z5869,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3417,(R (R Z7121 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z4692 u126 126),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5421,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6346,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3654,(R Z7294 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z791 79),Z4834,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1929,Z5564,Z1929,Z1929⟩,⟨(R u49 Z2914 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3878,Z7688,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z194,Z4318,Z194,Z194⟩,⟨Z1288,(R Z5001 u126 126),Z1288,Z1288⟩,⟨(R Z2238 u108 108),(R Z5760 u126 126),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3251 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4524,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,(R Z5116 u78 78),Z1496,Z1496⟩,⟨(R Z2503 u108 108),(R Z6008 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3491,(R Z7192 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z679,(R Z4728 u126 126),Z679,Z679⟩,⟨Z1761,Z5462,Z1761,Z1761⟩,⟨(R u113 Z2733 113),Z6532,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3716,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R Z940 u20 20),Z4866,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1967,Z5599,Z1967,Z1967⟩,⟨Z2972,(R (R (R Z6832 u40 40) u68 68) u104 104),Z2972,Z2972⟩,⟨Z4000,(R (R Z7716 u40 40) u104 104),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R (R Z7750 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u22 Z1086 22),(R Z4908 u78 78),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z286,Z4384,Z286,Z286⟩,⟨Z1324,Z5025,Z1324,Z1324⟩,⟨Z2319,(R Z5806 u126 126),Z2319,Z2319⟩,⟨(R u63 Z3274 63),Z7025,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z512,Z4578,Z512,Z512⟩,⟨(R u22 Z1517 22),(R Z5151 u78 78),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2536 113),Z6136,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3561,(R Z7246 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z739 15),(R Z4756 u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1827,Z5511,Z1827,Z1827⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z6638 u40 40) u104 104),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3763,(R (R Z7472 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4110,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4958,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2170 106),Z5708,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3128 63),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4446,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5050 u126 126),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2362,Z5857,Z2362,Z2362⟩,⟨Z3351,Z7072,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z573 28),Z4634,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5182 u78 78) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6212 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3620,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z759 15),Z4815,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1900,Z5542,Z1900,Z1900⟩,⟨Z2859,(R Z6720 u68 68),Z2859,Z2859⟩,⟨Z3848,Z7596,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4158 u78 78),(R Z7844 u108 108),(R u1 Z102 1)⟩,⟨Z1262,(R Z4978 u126 126),Z1262,Z1262⟩,⟨Z2193,Z5739,Z2193,Z2193⟩,⟨Z3202,Z6969,Z3202,Z3202⟩⟩,⟨⟨(R u1 Z411 1),Z4494,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1452,(R (R Z5101 u78 78) u126 126),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5927 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z621 15),Z4704,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6412,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3666,(R Z7344 u83 83),Z3666,Z3666⟩⟩,⟨⟨(R Z810 u78 78),Z4845,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1933,Z5578,Z1933,Z1933⟩,⟨(R u49 Z2932 49),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3882,(R Z7692 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4328,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 Z1292 28),Z5006,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2248,Z5776,Z2248,Z2248⟩,⟨(R u127 Z3256 127),Z6999,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z460,Z4538,Z460,Z460⟩,⟨Z1501,(R Z5125 u78 78),Z1501,Z1501⟩,⟨(R u49 Z2511 49),Z6030,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3498,(R Z7198 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z690,Z4736,Z690,Z690⟩,⟨Z1787,Z5469,Z1787,Z1787⟩,⟨(R u113 Z2744 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3726,Z7434,Z3726,Z3726⟩⟩,⟨⟨Z1037,Z4874,Z1037,Z1037⟩,⟨(R Z1971 u104 104),Z5606,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2988 u42 42),(R (R (R Z6841 u40 40) u68 68) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z4010,(R Z7725 u108 108),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,Z7757,(R u65 Z23 65)⟩,⟨(R u22 Z1096 22),(R Z4912 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2108 u42 42),(R Z5662 u126 126),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6902 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4404,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5030,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2342,Z5811,Z2342,Z2342⟩,⟨(R u127 Z3298 127),(R Z7030 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4588 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1527,(R Z5155 u78 78),Z1527,Z1527⟩,⟨Z2541,(R Z6152 u108 108),Z2541,Z2541⟩,⟨Z3586,(R Z7251 u82 82),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z744 79),(R Z4763 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u116 Z1847 116),Z5519,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u63 Z2820 63),(R (R Z6647 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3774,(R Z7481 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4118 u126 126),Z7806,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4964,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u106 Z2180 106),Z5713,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3164 127),Z6936,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,Z4458,Z353,Z353⟩,⟨(R u28 Z1397 28),Z5054,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2369 u42 42),(R Z5861 u126 126),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3359,(R Z7077 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u28 Z581 28),(R Z4646 u126 126),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R Z1630 u24 24),(R (R Z5186 u78 78) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6232 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3639,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z763 15),Z4821,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1913,Z5547,Z1913,Z1913⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6729 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3861,Z7604,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4174 u78 78),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1268,Z4983,Z1268,Z1268⟩,⟨Z2205,(R Z5749 u126 126),Z2205,Z2205⟩,⟨(R u63 Z3235 63),Z6984,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4508,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1471,(R Z5105 u78 78),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5968 u68 68) u83 83),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3458,(R (R Z7173 u82 82) u83 83),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z632 15),Z4712,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨Z2700,Z6446,Z2700,Z2700⟩,⟨Z3684,(R Z7351 u83 83),Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4855,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1943,Z5582,Z1943,Z1943⟩,⟨(R u113 Z2947 113),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z3903 u78 78),(R (R Z7698 u40 40) u104 104),(R Z3903 u78 78),(R Z3903 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4338,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,Z5010,Z1298,Z1298⟩,⟨Z2252,Z5780,Z2252,Z2252⟩,⟨(R u127 Z3261 127),(R Z7004 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4546,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u22 Z1505 22),(R Z5132 u78 78),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2524 49),Z6062,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z7218 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z694,Z4740,Z694,Z694⟩,⟨Z1797,Z5477,Z1797,Z1797⟩,⟨(R u22 Z2762 22),Z6566,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3739,Z7440,Z3739,Z3739⟩⟩,⟨⟨Z1065,Z4892,Z1065,Z1065⟩,⟨Z1975,Z5615,Z1975,Z1975⟩,⟨(R u106 Z2994 106),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z4018,Z7732,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,Z7768,(R u65 Z27 65)⟩,⟨Z1142,(R Z4917 u78 78),Z1142,Z1142⟩,⟨(R u106 Z2115 106),Z5670,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3071,(R Z6908 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),Z4412,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1343 28),Z5034,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2347,(R Z5816 u126 126),Z2347,Z2347⟩,⟨Z3317,(R Z7040 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),Z4608,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R Z5160 u78 78),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2549 49),(R Z6176 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3595,(R Z7257 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),Z4799,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1874,Z5532,Z1874,Z1874⟩,⟨(R u127 Z2837 127),(R (R Z6652 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3827,Z7584,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4136 u78 78),(R (R Z7821 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4969,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5717,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3183,(R Z6941 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4466 u126 126),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 Z1404 28),(R Z5090 u78 78),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u106 Z2375 106),(R Z5865 u126 126),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3397,(R (R Z7100 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4682,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1655 u92 92),(R Z5190 u78 78),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2634 113),Z6298,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3647,(R (R Z7286 u82 82) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z767 15),(R Z4825 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1920,Z5555,Z1920,Z1920⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6737 u68 68),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3874,(R (R Z7616 u40 40) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4184 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1283,Z4989,Z1283,Z1283⟩,⟨Z2230,Z5753,Z2230,Z2230⟩,⟨(R u63 Z3247 63),Z6990,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4516,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1481,(R Z5111 u78 78),Z1481,Z1481⟩,⟨(R Z2478 u40 40),(R (R (R Z6002 u40 40) u68 68) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3465,(R (R (R Z7183 u82 82) u83 83) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z658 79),(R Z4720 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1751,Z5452,Z1751,Z1751⟩,⟨(R u49 Z2719 49),(R (R Z6506 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3701,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3701,Z3701⟩⟩,⟨⟨(R Z888 u20 20),Z4862,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1957,(R Z5586 u126 126),Z1957,Z1957⟩,⟨(R u113 Z2956 113),(R (R Z6788 u68 68) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3990,Z7711,Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z247,Z4354,Z247,Z247⟩,⟨(R u28 Z1303 28),Z5015,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2262,Z5784,Z2262,Z2262⟩,⟨(R u63 Z3266 63),Z7010,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z488,Z4556,Z488,Z488⟩,⟨(R u22 Z1509 22),(R Z5138 u78 78),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2528 113),Z6078,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3536,(R (R Z7222 u82 82) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z726 15),Z4745,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1812,Z5499,Z1812,Z1812⟩,⟨(R u22 Z2771 22),(R (R Z6602 u40 40) u104 104),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3746,Z7447,Z3746,Z3746⟩⟩,⟨⟨(R Z1072 u86 86),Z4898,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2001 u40 40),Z5639,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3011 106),(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z4034,Z7739,Z4034,Z4034⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28222 ok28222)
