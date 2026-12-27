import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s19837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837755296490422296) (lf 57349) (lf 57349)) (node (lf 352291) (lf 1135030259721961544) (lf 352291) (lf 352291)) (node (lf 981902380672499858) (lf 891787498916200456) (lf 981902380672499858) (lf 981902380672499858)) (lf 3408153)) (node (node (lf 79791760533807327459983364) (lf 1080987063388209176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1974447) (lf 860278798225293332) (lf 1974447) (lf 1974447)) (node (lf 139103322218653) (lf 6567788577942053109796) (lf 139103322218653) (lf 139103322218653)) (lf 3490139)) (node (node (lf 3422740499) (lf 819754091852234792) (lf 3422740499) (lf 3422740499)) (node (lf 67623924949035) (lf 1004423674591936554) (lf 67623924949035) (lf 67623924949035)) (node (lf 15772246187) (lf 91265371340838) (lf 15772246187) (lf 15772246187)) (lf 13690757144)) (node (node (lf 51131384569877) (lf 9298023803242437673012) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933703852103) (lf 120952655151184) (lf 48933703852103) (lf 48933703852103)) (lf 16846315739) (lf 927847087293972544))) (node (node (node (lf 1335431) (lf 131948911853592) (lf 1335431) (lf 1335431)) (node (lf 25841275035655) (lf 9298239990318203011150) (lf 25841275035655) (lf 25841275035655)) (node (lf 118211661586583) (lf 747674509863337996) (lf 118211661586583) (lf 118211661586583)) (lf 3424553)) (node (node (lf 13624369291) (lf 6862999529118679597084) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 1004418175557320724) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332555800657) (lf 909817289648832548) (lf 53332555800657) (lf 53332555800657)) (lf 3375473)) (node (node (lf 3556974613) (lf 1080966172666970152) (lf 3556974613) (lf 3556974613)) (node (lf 35738221977629) (lf 122608834625592) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584210991) (lf 5369200696) (lf 7584210991) (lf 7584210991)) (lf 927831143905607708)) (node (node (lf 990879889489084556) (lf 8265069186607118663734) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410282221707) (lf 630578720528236552) (lf 120410282221707) (lf 120410282221707)) (lf 16980599005) (lf 138552156643452))) (node (node (node (lf 9463472261) (lf 1135007169977434136) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 105012487749640) (lf 58827831894059) (lf 58827831894059)) (node (lf 51133398278219) (lf 8117306064141126238228) (lf 51133398278219) (lf 51133398278219)) (lf 3359035)) (node (node (lf 13758505101) (lf 918839887569354780) (lf 13758505101) (lf 13758505101)) (node (lf 31339638464533) (lf 1004410480049553444) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892547) (lf 945846087607533604) (lf 1892547) (lf 1892547)) (lf 3383707)) (node (node (lf 12282159251) (lf 117661435084840) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 122609640030268) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200723024) (lf 129749620490296) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 837765199141748782)) (node (node (lf 1564833) (lf 9298239979323086733370) (lf 1564833) (lf 1564833)) (node (lf 130305886822541) (lf 6272640657369000624136) (lf 130305886822541) (lf 130305886822541)) (lf 1958079) (lf 1008885487810838544))) (node (node (node (lf 11208302727) (lf 138546787188760) (lf 11208302727) (lf 11208302727)) (node (lf 1941669) (lf 860278797688422412) (lf 1941669) (lf 1941669)) (node (lf 53332555816989) (lf 81369766494228) (lf 53332555816989) (lf 53332555816989)) (lf 3211591)) (node (node (lf 13892968591) (lf 1135019266753396764) (lf 13892968591) (lf 13892968591)) (node (lf 104465887019174) (lf 882810541465698342) (lf 104465887019174) (lf 104465887019174)) (node (lf 16040911047) (lf 8707664934791293583398) (lf 16040911047) (lf 16040911047)) (lf 837759150552727568)) (node (node (lf 3959660571) (lf 112161863565358) (lf 3959660571) (lf 3959660571)) (node (lf 13691822274) (lf 108858027147334) (lf 13691822274) (lf 13691822274)) (node (lf 1990837) (lf 107758045757508) (lf 1990837) (lf 1990837)) (lf 864791194952532022)) (node (node (lf 6509830173) (lf 9298167925027583557696) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 945830694041878536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3211529) (lf 1080943082922901520)))) (node (node (node (node (lf 548869) (lf 963856087935844376) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 1080977173957705806) (lf 1400995) (lf 1400995)) (node (lf 6241853523) (lf 1062924286098604040) (lf 6241853523) (lf 6241853523)) (lf 3473693)) (node (node (lf 79174032212100) (lf 837755296490520604) (lf 79174032212100) (lf 79174032212100)) (node (lf 131954281660560) (lf 1004400583371014164) (lf 131954281660560) (lf 131954281660560)) (node (lf 1135030266232520860) (lf 7453232293481722200100) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3408225)) (node (node (lf 10134659219) (lf 112162266054696) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 882810542271004722) (lf 138001260109995) (lf 138001260109995)) (node (lf 1639371844329750628) (lf 909820588183715882) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 123156241842200)) (node (node (lf 85837127663781805736280084) (lf 9298167918430513791028) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535120437257) (lf 115455096979538) (lf 44535120437257) (lf 44535120437257)) (lf 16846119099) (lf 1008911880586788928))) (node (node (node (lf 1335443) (lf 819754091852234776) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 8855446081551400173658) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 122060220711062) (lf 990868890009927692) (lf 122060220711062) (lf 122060220711062)) (lf 3309867)) (node (node (lf 9887580933094851559428) (lf 8855247889082935050268) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929043885775664726162) (lf 1004423673115541524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 106390194929471083827036192) (lf 1062939679261130788) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3506545)) (node (node (lf 99516339626117) (lf 963875879145439272) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564735) (lf 14965932088) (lf 1564735) (lf 1564735)) (node (lf 16175194347) (lf 909834881834975288) (lf 16175194347) (lf 16175194347)) (lf 1134996726765027356)) (node (node (lf 270351) (lf 864793387868880954) (lf 270351) (lf 270351)) (node (lf 8043708269824413548682) (lf 666607515668217864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1056891) (lf 1135024764781297750))) (node (node (node (lf 10000375941) (lf 1135009369000722456) (lf 10000375941) (lf 10000375941)) (node (lf 12550791339) (lf 891787499385962504) (lf 12550791339) (lf 12550791339)) (node (lf 121510733439179) (lf 8707610881700160389140) (lf 121510733439179) (lf 121510733439179)) (lf 3408193)) (node (node (lf 1171471) (lf 9298023790048298139676) (lf 1171471) (lf 1171471)) (node (lf 12148170917) (lf 945860936114782244) (lf 12148170917) (lf 12148170917)) (node (lf 1925283) (lf 765703200144965670) (lf 1925283) (lf 1925283)) (lf 89619861889040)) (node (node (lf 14429905047) (lf 1080977167783411752) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 1004411581708681284) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1974509) (lf 129749620555832) (lf 1974509) (lf 1974509)) (lf 981880387217866798)) (node (node (lf 1564827) (lf 1008911876090298432) (lf 1564827) (lf 1564827)) (node (lf 1062962225558880396) (lf 747672310303211528) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8658067521) (lf 810727101253877776))) (node (node (node (lf 11208417415) (lf 123158993305624) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 122604942196748) (lf 25841409253391) (lf 25841409253391)) (node (lf 8389402717) (lf 891794094777925652) (lf 8389402717) (lf 8389402717)) (lf 3244363)) (node (node (lf 10035172900632860393480) (lf 8043744272225569259548) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813353) (lf 105014501179430) (lf 31339772813353) (lf 31339772813353)) (node (lf 1966310) (lf 91265371144230) (lf 1966310) (lf 1966310)) (lf 981874338628845584)) (node (node (lf 10537361555) (lf 9298086850338686091310) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 1004423676470984774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798647) (lf 990899676335767620) (lf 7986798647) (lf 7986798647)) (lf 1080963977066709046)) (node (node (lf 4362346513) (lf 123158993305672) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192783) (lf 882780298319200264) (lf 62128917192783) (lf 62128917192783)) (lf 3178765) (lf 1080976070419546128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95660598951960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927599102173218) (lf 1135026966556016730) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6241804309) (lf 666609716033650700) (lf 6241804309) (lf 6241804309)) (lf 3522847)) (node (node (lf 9664798852) (lf 1008892084880736284) (lf 9664798852) (lf 9664798852)) (node (lf 32439284424723) (lf 105013293056020) (lf 32439284424723) (lf 32439284424723)) (node (lf 778331) (lf 8707610890496253411364) (lf 778331) (lf 778331)) (lf 3514795)) (node (node (lf 12013723795) (lf 837769590141796392) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998013082) (lf 97862910935090) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980484331) (lf 93464394596394) (lf 16980484331) (lf 16980484331)) (lf 783715955829489692)) (node (node (lf 86322065875085) (lf 918839889314185270) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328519692063694914) (lf 122610311200856) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 68726792364093) (lf 113262784528456))) (node (node (node (lf 1409359877) (lf 963869282075574296) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 107764958093380) (lf 31338833174565) (lf 31338833174565)) (node (lf 53332287348809) (lf 76971720179724) (lf 53332287348809) (lf 53332287348809)) (lf 3506479)) (node (node (lf 1206980094371930116) (lf 8264961085922410414108) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 33538930286643) (lf 860280998322323492) (lf 33538930286643) (lf 33538930286643)) (node (lf 876645) (lf 1062939679261163556) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 98966046916740) (lf 13690798120) (lf 98966046916740) (lf 98966046916740)) (node (lf 516143) (lf 122610311200824) (lf 516143) (lf 516143)) (node (lf 16040911055) (lf 1062957271447273528) (lf 16040911055) (lf 16040911055)) (lf 13086818344)) (node (node (lf 778267) (lf 8265006138411358617658) (lf 778267) (lf 778267)) (node (lf 121509793849541) (lf 6272631650169745866760) (lf 121509793849541) (lf 121509793849541)) (lf 1007727) (lf 1135030262339436640))) (node (node (node (lf 13221798021) (lf 1008911876090232856) (lf 13221798021) (lf 13221798021)) (node (lf 15772115115) (lf 1004418174752014344) (lf 15772115115) (lf 15772115115)) (node (lf 138003407855819) (lf 801722101559345172) (lf 138003407855819) (lf 138003407855819)) (lf 3522881)) (node (node (lf 5301739535) (lf 981870486714122268) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 990896932388569124) (lf 1499191) (lf 1499191)) (node (lf 7315693637) (lf 7748398214159633039398) (lf 7315693637) (lf 7315693637)) (lf 13691543619)) (node (node (lf 48929945329673) (lf 1080983764853276712) (lf 48929945329673) (lf 48929945329673)) (node (lf 614467) (lf 945863686705791044) (lf 614467) (lf 614467)) (node (lf 7718199347) (lf 108857020432444) (lf 7718199347) (lf 7718199347)) (lf 819754099167117364)) (node (node (lf 1826967) (lf 1008918479602712640) (lf 1826967) (lf 1826967)) (node (lf 44535523139655) (lf 765686707470549000) (lf 44535523139655) (lf 44535523139655)) (lf 3162371) (lf 1080943082922639376))) (node (node (node (lf 1122313) (lf 981897974504865816) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852366) (lf 76972189941772) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709890977997) (lf 7748515297854340235284) (lf 123709890977997) (lf 123709890977997)) (lf 3539279)) (node (node (lf 10035389081661512712200) (lf 8855446047466539712540) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772715033) (lf 990896932522786854) (lf 31339772715033) (lf 31339772715033)) (node (lf 7181262891) (lf 909818389160493094) (lf 7181262891) (lf 7181262891)) (lf 89620666875928)) (node (node (lf 12550627475) (lf 8264961099116549947444) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575865442498) (lf 111057050468426) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389615707) (lf 120952453791824) (lf 8389615707) (lf 8389615707)) (lf 112162669617210)) (node (node (lf 12953329821) (lf 1008919572671742024) (lf 12953329821) (lf 12953329821)) (node (lf 53331750363153) (lf 74772696760328) (lf 53331750363153) (lf 53331750363153)) (lf 3326221) (lf 8855364976076177129488)))) (node (node (node (node (lf 1335429) (lf 4832165912) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 8265123242996786741326) (lf 12148056197) (lf 12148056197)) (node (lf 5973254165) (lf 738667310071709708) (lf 5973254165) (lf 5973254165)) (lf 3260709)) (node (node (lf 5033517067) (lf 6862972507520915324956) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319406406334308386) (lf 1004411578487455764) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1827035) (lf 801730898994544676) (lf 1827035) (lf 1827035)) (lf 3178861)) (node (node (lf 29138736029715) (lf 1008906378532012072) (lf 29138736029715) (lf 29138736029715)) (node (lf 68723839311931) (lf 14965768248) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135039063399416012) (lf 97861904072754) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 89620667236380)) (node (node (lf 121506572181645) (lf 1008906378532159542) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385788735498) (lf 5460866824533992112136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 114852675792889672121417788) (lf 138549404860488))) (node (node (node (lf 2483134469) (lf 864791188308672536) (lf 2483134469) (lf 2483134469)) (node (lf 1333096278779019272) (lf 1004392885984198664) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 6510288921) (lf 738671706776043540) (lf 6510288921) (lf 6510288921)) (lf 3277107)) (node (node (lf 86321394720901) (lf 8264979100320919928860) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661834773) (lf 122606552809508) (lf 33538661834773) (lf 33538661834773)) (node (lf 942187) (lf 891802892078989348) (lf 942187) (lf 942187)) (lf 3416479)) (node (node (lf 3691192343) (lf 123151745351720) (lf 3691192343) (lf 3691192343)) (node (lf 1564847) (lf 107758515421244) (lf 1564847) (lf 1564847)) (node (lf 1974385) (lf 111056580591672) (lf 1974385) (lf 1974385)) (lf 131952334995496)) (node (node (lf 86441664369572614215221262) (lf 1008918479200059450) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121509793849485) (lf 7305649318299359805448) (lf 121509793849485) (lf 121509793849485)) (lf 115457138689183988937637950) (lf 810727101253746704))) (node (node (node (lf 4764803079) (lf 117653516124184) (lf 4764803079) (lf 4764803079)) (node (lf 1941675) (lf 1004423672310235144) (lf 1941675) (lf 1941675)) (node (lf 9224371956382669815962) (lf 891794094777892884) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227973)) (node (node (lf 9731956875) (lf 927853683893977116) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258007) (lf 860280998456541222) (lf 65424633258007) (lf 65424633258007)) (node (lf 13208400242012120989734) (lf 7231925408891845099558) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 89619861667856)) (node (node (lf 84628054144109948558278664) (lf 6862999539014284247086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1663171) (lf 122608700555332) (lf 1663171) (lf 1663171)) (node (lf 16846315731) (lf 115454627168316) (lf 16846315731) (lf 16846315731)) (lf 1008905283517022260)) (node (node (lf 1318945) (lf 8855365002464456196160) (lf 1318945) (lf 1318945)) (node (lf 1071978770998051014) (lf 882780298319167496) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3285391) (lf 927820693310603280))) (node (node (node (lf 40133852274697) (lf 1008923970718318616) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 122604942458892) (lf 16040452263) (lf 16040452263)) (node (lf 121510733389981) (lf 990873288056635412) (lf 121510733389981) (lf 121510733389981)) (lf 3424599)) (node (node (lf 720655664502898824) (lf 112161863352360) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953443865) (lf 882810541734133802) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040943819) (lf 1062940778772791334) (lf 16040943819) (lf 16040943819)) (lf 102265520603160)) (node (node (lf 14698373275) (lf 9297996781644673400884) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 122609640030288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980599027) (lf 1080966176089964602)) (node (node (lf 15101075617) (lf 1008923970718318664) (lf 15101075617) (lf 15101075617)) (node (lf 6107619411) (lf 882780299124572168) (lf 6107619411) (lf 6107619411)) (lf 3490065) (lf 8855446040869469945872))))) (node (node (node (node (node (lf 90117) (lf 864776894657298456) (lf 90117) (lf 90117)) (node (lf 417827) (lf 1135039055815114824) (lf 417827) (lf 417827)) (node (lf 1089988771729391762) (lf 909801897425715208) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3424537)) (node (node (lf 79791760605864921497911300) (lf 1135030259721961496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1581201) (lf 1004393986301149204) (lf 1581201) (lf 1581201)) (node (lf 139103053652125) (lf 747687701855387684) (lf 139103053652125) (lf 139103053652125)) (lf 3539291)) (node (node (lf 3422773267) (lf 837768490630152232) (lf 3422773267) (lf 3422773267)) (node (lf 67623924883483) (lf 105015306289202) (lf 67623924883483) (lf 67623924883483)) (node (lf 1941613) (lf 8707854085975643488294) (lf 1941613) (lf 1941613)) (lf 117658683621400)) (node (node (lf 51131384569869) (lf 1008918478797406260) (lf 51131384569869) (lf 51131384569869)) (node (lf 44535120453641) (lf 122610311200848) (lf 44535120453641) (lf 44535120453641)) (lf 16846315707) (lf 963875884313002048))) (node (node (node (lf 1597575) (lf 138546786926616) (lf 1597575) (lf 1597575)) (node (lf 30239724199943) (lf 8265123247394833252438) (lf 30239724199943) (lf 30239724199943)) (node (lf 122060220809414) (lf 76969840934924) (lf 122060220809414) (lf 122060220809414)) (lf 3162411)) (node (node (lf 13624500363) (lf 7084360458003596869660) (lf 13624500363) (lf 13624500363)) (node (lf 102816485367955) (lf 105013293285396) (lf 102816485367955) (lf 102816485367955)) (node (lf 106389051217826615441096736) (lf 90165322645540) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3408241)) (node (node (lf 3557007381) (lf 1135009369000722472) (lf 3557007381) (lf 3557007381)) (node (lf 68723839311925) (lf 111063492804664) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449960495) (lf 5906071608) (lf 7449960495) (lf 7449960495)) (lf 981874339434151964)) (node (node (lf 990878240020267148) (lf 8855364996966898057270) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129206375243915) (lf 8117197971152999383048) (lf 129206375243915) (lf 129206375243915)) (lf 139105067180253) (lf 1135020366734786638))) (node (node (node (lf 10000343173) (lf 864793387331960856) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 882810539452432392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 104576584825608357357961242) (lf 747678905762365460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3506491)) (node (node (lf 10537246853) (lf 7600923335263932383260) (lf 10537246853) (lf 10537246853)) (node (lf 33538661720085) (lf 1004411579561197604) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892515) (lf 8117513238520078680100) (lf 1892515) (lf 1892515)) (lf 3473791)) (node (node (lf 14429642899) (lf 123158993305640) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 12818513980) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1657395039200706640) (lf 115454627168312) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 864786796906020910)) (node (node (lf 1826977) (lf 112163071524928) (lf 1826977) (lf 1826977)) (node (lf 130306960629901) (lf 747672308692598792) (lf 130306960629901) (lf 130306960629901)) (lf 137454927200446) (lf 6862891436130552741904))) (node (node (node (lf 13355786375) (lf 113263388508184) (lf 13355786375) (lf 13355786375)) (node (lf 1941645) (lf 860280996711710732) (lf 1941645) (lf 1941645)) (node (lf 8389369947) (lf 990873288056438804) (lf 8389369947) (lf 8389369947)) (lf 3227975)) (node (node (lf 1187857) (lf 8043708243428550230044) (lf 1187857) (lf 1187857)) (node (lf 104465887019158) (lf 1004410480183771174) (lf 104465887019158) (lf 104465887019158)) (node (lf 16040911015) (lf 91263492096038) (lf 16040911015) (lf 16040911015)) (lf 864780748316999696)) (node (node (lf 6107144219) (lf 927853685101936686) (lf 6107144219) (lf 6107144219)) (node (lf 13222035588) (lf 122608834707526) (lf 13222035588) (lf 13222035588)) (node (lf 2072757) (lf 1062957271447371844) (lf 2072757) (lf 2072757)) (lf 112162401181750)) (node (node (lf 2214797329) (lf 9298239982621621616704) (lf 2214797329) (lf 2214797329)) (node (lf 53331750412361) (lf 74772696727560) (lf 53331750412361) (lf 53331750412361)) (lf 3227913) (lf 1134986279256653840)))) (node (node (node (node (lf 90119) (lf 1008892084880637976) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 1135020369486250062) (lf 1466531) (lf 1466531)) (node (lf 5973368901) (lf 6051198665889813790732) (lf 5973368901) (lf 5973368901)) (lf 3490077)) (node (node (lf 79174032212100) (lf 864776894657396764) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 105013293023252) (lf 1466419) (lf 1466419)) (node (lf 1135028616763637916) (lf 747687703466000420) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3440993)) (node (node (lf 10403094675) (lf 963869282075574312) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 97862910869554) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1639378441600868458) (lf 93464394399786) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 131952334995480)) (node (node (lf 85837127663781805736280076) (lf 7084387493895012302902) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166948361) (lf 122609640079442) (lf 48933166948361) (lf 48933166948361)) (lf 9298289549712696230074) (lf 1080969474624847936))) (node (node (node (lf 7158066364012550996100) (lf 864790088797028376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 9298167939321234718810) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6510288983) (lf 1062926485121597452) (lf 6510288983) (lf 6510288983)) (lf 3326251)) (node (node (lf 1206973497100812292) (lf 9297969746852769595420) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929061900174174208146) (lf 1062972117538930708) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101313244) (lf 909817289648865316) (lf 15101313244) (lf 15101313244)) (lf 3539313)) (node (node (lf 810733704834072708) (lf 1008911876090232872) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532543) (lf 122609640030264) (lf 532543) (lf 532543)) (node (lf 16175194319) (lf 107757508788280) (lf 16175194319) (lf 16175194319)) (lf 95668450738216)) (node (node (lf 778273) (lf 918839889582620730) (lf 778273) (lf 778273)) (node (lf 8634004080183119200394) (lf 666607517010395144) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1056879) (lf 1008926174237950042))) (node (node (node (lf 13221601413) (lf 105557948629016) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 1004413776705437704) (lf 11745452171) (lf 11745452171)) (node (lf 138003542139091) (lf 765693304271880212) (lf 138003542139091) (lf 138003542139091)) (lf 3440961)) (node (node (lf 1140973579) (lf 112160655605788) (lf 1140973579) (lf 1140973579)) (node (lf 12148170901) (lf 1004418176631062564) (lf 12148170901) (lf 12148170901)) (node (lf 1990851) (lf 7231889380094826070054) (lf 1990851) (lf 1990851)) (lf 89620667195420)) (node (node (lf 963870385950048390) (lf 981902372551442472) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953567392) (lf 909834889686761540) (lf 12953567392) (lf 12953567392)) (node (lf 1990771) (lf 891820483057057852) (lf 1990771) (lf 1990771)) (lf 1008901984982138926)) (node (node (lf 1826971) (lf 1080969471201968192) (lf 1826971) (lf 1826971)) (node (lf 1062970472097464460) (lf 747672310840082440) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8657969249) (lf 79169669365776))) (node (node (node (lf 13355901063) (lf 131955086458904) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 105012756185100) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510321693) (lf 81369229656084) (lf 6510321693) (lf 6510321693)) (lf 3293515)) (node (node (lf 10035389073414974177288) (lf 8265105201110486532124) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772813337) (lf 945860936248999974) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925227) (lf 990883183661088806) (lf 1925227) (lf 1925227)) (lf 1008895936393117712)) (node (node (lf 10537361547) (lf 6863008549512073887796) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 111057050402890) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986667575) (lf 1062957271447437380) (lf 7986667575) (lf 7986667575)) (lf 1135007172595253302)) (node (node (lf 6509830161) (lf 131955086458952) (lf 6509830161) (lf 6509830161)) (node (lf 53331750412305) (lf 891787497708158984) (lf 53331750412305) (lf 53331750412305)) (lf 3195149) (lf 7896134284241535614992)))) (node (node (node (node (lf 1106053) (lf 98959536488472) (lf 1106053) (lf 1106053)) (node (lf 10773348921001831055364) (lf 1080987069562355808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5570600981) (lf 666609716570521612) (lf 5570600981) (lf 5570600981)) (lf 3178789)) (node (node (lf 1138699) (lf 1080949679992406044) (lf 1138699) (lf 1138699)) (node (lf 63225878470707) (lf 122605479100436) (lf 63225878470707) (lf 63225878470707)) (node (lf 778327) (lf 765702100633337892) (lf 778327) (lf 778327)) (lf 3539297)) (node (node (lf 12013756563) (lf 864791188308672552) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 122607492595762) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980517101) (lf 97860561862706) (lf 16980517101) (lf 16980517101)) (lf 819744752848519196)) (node (node (lf 121506572230805) (lf 9298023804341949300790) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175256455500754599946) (lf 129755190755416) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 14020102025499227553884) (lf 117660831105096))) (node (node (node (lf 2483101701) (lf 981883680853491736) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1004379691844468744) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332287348761) (lf 990868890010124300) (lf 53332287348761) (lf 53332287348761)) (lf 3522863)) (node (node (lf 86321394720907) (lf 7084387479601361141788) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638579237) (lf 860285396368900132) (lf 31339638579237) (lf 31339638579237)) (node (lf 942181) (lf 882795692287361060) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 810733704834072708) (lf 113254932742184) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581247) (lf 129755190755384) (lf 1581247) (lf 1581247)) (node (lf 16040911023) (lf 108857020432440) (lf 16040911023) (lf 16040911023)) (lf 13691543592)) (node (node (lf 188431) (lf 8855301948771138011194) (lf 188431) (lf 188431)) (node (lf 130305886871749) (lf 738665109437841416) (lf 130305886871749) (lf 130305886871749)) (lf 1007711) (lf 1135039058432458864))) (node (node (node (lf 7231862348606289805445) (lf 1135012667535654936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913991695749628042) (lf 105012487979016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003407790235) (lf 801722102901522452) (lf 138003407790235) (lf 138003407790235)) (lf 3547567)) (node (node (lf 3154239499) (lf 1008892084880998428) (lf 3154239499) (lf 3154239499)) (node (lf 31339772796967) (lf 1004423674189283364) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693605) (lf 8117333095634495160358) (lf 7315693605) (lf 7315693605)) (lf 123156241842243)) (node (node (lf 48932092846101) (lf 1080987063388209192) (lf 48932092846101) (lf 48932092846101)) (node (lf 680003) (lf 1004418178778546244) (lf 680003) (lf 680003)) (node (lf 2056435) (lf 111056043720764) (lf 2056435) (lf 2056435)) (lf 837768497676632116)) (node (node (lf 1564815) (lf 1135019269169315904) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465358) (lf 765686708812726280) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3187075) (lf 810727102596153360))) (node (node (node (lf 22541129293831) (lf 1008919572671741976) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328850567594819598) (lf 945860934504169484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 139103322218715) (lf 882786896731209748) (lf 139103322218715) (lf 139103322218715)) (lf 3211601)) (node (node (lf 9731956873) (lf 9298167905236374257692) (lf 9731956873) (lf 9731956873)) (node (lf 35737953542185) (lf 1004423674323501094) (lf 35737953542185) (lf 35737953542185)) (node (lf 16040960235) (lf 91264834306086) (lf 16040960235) (lf 16040960235)) (lf 95668450738200)) (node (node (lf 14698111123) (lf 9297978767246163886132) (lf 14698111123) (lf 14698111123)) (node (lf 963883583311200390) (lf 122609103208522) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389615675) (lf 129749620555856) (lf 8389615675) (lf 8389615675)) (lf 927843788759089210)) (node (node (lf 15100813469) (lf 1080977167783411784) (lf 15100813469) (lf 15100813469)) (node (lf 62127843385361) (lf 990866690986704904) (lf 62127843385361) (lf 62127843385361)) (lf 3375377) (lf 8043744265628499492880)))) (node (node (node (node (lf 1597573) (lf 13690535960) (lf 1597573) (lf 1597573)) (node (lf 98967120789636) (lf 9298140911126400680014) (lf 98967120789636) (lf 98967120789636)) (node (lf 6241689621) (lf 6272640659568023879692) (lf 6241689621) (lf 6241689621)) (lf 3309861)) (node (node (lf 9597722763) (lf 918829991964557340) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 1004413777510744084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827031) (lf 90163980468260) (lf 1827031) (lf 1827031)) (lf 3244397)) (node (node (lf 29139004465171) (lf 1080963973643681832) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064504349) (lf 107764957872184) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584211051) (lf 1062947375842558002) (lf 7584211051) (lf 7584211051)) (lf 112160655302684)) (node (node (lf 720662262378037388) (lf 1080963973643829302) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410416455883) (lf 6051162634893771505672) (lf 120410416455883) (lf 120410416455883)) (lf 14020088513050138345532) (lf 119860458971226))) (node (node (node (lf 4630618117) (lf 100060390408216) (lf 4630618117) (lf 4630618117)) (node (lf 1333096278779002888) (lf 860278797419986952) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 5973286937) (lf 738671708118220820) (lf 5973286937) (lf 5973286937)) (lf 3424565)) (node (node (lf 9731940485) (lf 8855274910680699322396) (lf 9731940485) (lf 9731940485)) (node (lf 29140480991253) (lf 105014366797860) (lf 29140480991253) (lf 29140480991253)) (node (lf 106994141370981130044981282) (lf 909817290051633188) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506557)) (node (node (lf 5838675991) (lf 131948912115752) (lf 5838675991) (lf 5838675991)) (node (lf 1581121) (lf 122608700391484) (lf 1581121) (lf 1581121)) (node (lf 1657395039200723052) (lf 1062960569982206008) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 138549404860456)) (node (node (lf 1319067) (lf 1135019268766662714) (lf 1319067) (lf 1319067)) (node (lf 130305886871693) (lf 738665111048454152) (lf 130305886871693) (lf 130305886871693)) (lf 2056431) (lf 864770297587499024))) (node (node (node (lf 4765048839) (lf 119852807815192) (lf 4765048839) (lf 4765048839)) (node (lf 11476967565) (lf 1062972116733624328) (lf 11476967565) (lf 11476967565)) (node (lf 1810525) (lf 909808493555810324) (lf 1810525) (lf 1810525)) (lf 3293509)) (node (node (lf 9731956871) (lf 981896879422521372) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 860285396503117862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1958119) (lf 7453286337776762372134) (lf 1958119) (lf 1958119)) (lf 783715955024183312)) (node (node (lf 84628054252200188107210772) (lf 918833291707449390) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1728707) (lf 990899682979577924) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 120952453791804) (lf 16846315699) (lf 16846315699)) (lf 1080962877555081268)) (node (node (lf 2214830105) (lf 9298086860234290741312) (lf 2214830105) (lf 2214830105)) (node (lf 999912930287337614) (lf 891787497708126216) (lf 999912930287337614) (lf 999912930287337614)) (lf 3293443) (lf 963849490866438160))) (node (node (node (lf 40134926016521) (lf 1080981565829988376) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959233624260750) (lf 1004423672578670604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 139103053766813) (lf 8117513229723985657876) (lf 139103053766813) (lf 139103053766813)) (lf 3359067)) (node (node (lf 1204243) (lf 927837185984806952) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 93464864358442) (lf 1531963) (lf 1531963)) (node (lf 16040943787) (lf 8707745999584586399782) (lf 16040943787) (lf 16040943787)) (lf 105564055535640)) (node (node (lf 1286173) (lf 864790089333997620) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 12818514000) (lf 44535120453701) (lf 44535120453701)) (lf 16980599019) (lf 1135009371618508858)) (node (node (lf 1335331) (lf 1135024762163740744) (lf 1335331) (lf 1335331)) (node (lf 50033618214931) (lf 882780299661443080) (lf 50033618214931) (lf 50033618214931)) (lf 3522833) (lf 85764591550488))))) (node (node (node (node (node (lf 155653) (lf 85766739034136) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 981897982155374670) (lf 1351843) (lf 1351843)) (node (lf 1089990970752647314) (lf 74772696924168) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3375389)) (node (node (lf 79791760605869319544422404) (lf 810733698323644444) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1974465) (lf 1004396185324437524) (lf 1974465) (lf 1974465)) (node (lf 1135030266232520908) (lf 747687702123823140) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3318163)) (node (node (lf 5570453523) (lf 864790088797028392) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 122607492333618) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68727060930667) (lf 801734196187250730) (lf 68727060930667) (lf 68727060930667)) (lf 117660831105048)) (node (node (lf 85835946946058649289785356) (lf 8265105214304626065460) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 48933166964745) (lf 129749620613200) (lf 48933166964745) (lf 48933166964745)) (lf 16846250203) (lf 963877535526600768))) (node (node (node (lf 1204363) (lf 112161863352344) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 8855446079352376918102) (lf 56628540203047) (lf 56628540203047)) (node (lf 999917328870719638) (lf 882782497342423052) (lf 999917328870719638) (lf 999917328870719638)) (lf 3244331)) (node (node (lf 7453250302387237781643) (lf 918833290499489820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6863008549520194945170) (lf 81370236518420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 106390194929471084095537184) (lf 945846087204667428) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3457393)) (node (node (lf 83417800140907063963435012) (lf 105557948629032) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723839311901) (lf 122609103093816) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449927727) (lf 120952453562424) (lf 7449927727) (lf 7449927727)) (lf 1008895937198424092)) (node (node (lf 990879889489035404) (lf 8265105215404137693238) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 129207314800843) (lf 6051198663690790535176) (lf 129207314800843) (lf 129207314800843)) (lf 16980484317) (lf 1008923975214694486))) (node (node (node (lf 11074084997) (lf 112162668757016) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 882780300131205128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357895706) (lf 747678906030800916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3350935)) (node (node (lf 13758603405) (lf 8265006121918684200988) (lf 13758603405) (lf 13758603405)) (node (lf 11363464596172608667668) (lf 105014366961700) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1990891) (lf 990882084149723172) (lf 1990891) (lf 1990891)) (lf 3506559)) (node (node (lf 12282159239) (lf 131955086458920) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 14965997628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194349) (lf 1062964968028782648) (lf 16175194349) (lf 16175194349)) (lf 112161864310830)) (node (node (lf 1269911) (lf 927847081589669952) (lf 1269911) (lf 1269911)) (node (lf 1062970472097464516) (lf 747672308961034248) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8658067569) (lf 7084252365015470014480))) (node (node (node (lf 11208351879) (lf 117661435084824) (lf 11208351879) (lf 11208351879)) (node (lf 129753781928076) (lf 860285394758287372) (lf 129753781928076) (lf 129753781928076)) (node (lf 6241869853) (lf 1062930883168108564) (lf 6241869853) (lf 6241869853)) (lf 3162443)) (node (node (lf 44531361898505) (lf 8265069172313467502620) (lf 44531361898505) (lf 44531361898505)) (node (lf 104465886920854) (lf 891817740720455718) (lf 104465886920854) (lf 104465886920854)) (node (lf 15503777959) (lf 882796790993584166) (lf 15503777959) (lf 15503777959)) (lf 107212047974416)) (node (node (lf 3959644179) (lf 1008918478394753070) (lf 3959644179) (lf 3959644179)) (node (lf 112163408068740) (lf 108858027212870) (lf 112163408068740) (lf 112163408068740)) (node (lf 16913416372) (lf 945863679793578052) (lf 16913416372) (lf 16913416372)) (lf 981884785264377910)) (node (node (lf 4362346521) (lf 113263388508232) (lf 4362346521) (lf 4362346521)) (node (lf 62127843434569) (lf 990866690986672136) (lf 62127843434569) (lf 62127843434569)) (lf 3293449) (lf 927853683088670736)))) (node (node (node (node (lf 155655) (lf 1080949679992307736) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 1008923977966157910) (lf 1351717) (lf 1351717)) (node (lf 5973368853) (lf 666609714423037964) (lf 5973368853) (lf 5973368853)) (lf 3522845)) (node (node (lf 9195012228) (lf 85766739132444) (lf 9195012228) (lf 9195012228)) (node (lf 32439284441139) (lf 81370236256276) (lf 32439284441139) (lf 32439284441139)) (node (lf 1826911) (lf 747687704002871332) (lf 1826911) (lf 1826911)) (lf 3473761)) (node (node (lf 12013707411) (lf 1008905279020367912) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078634) (lf 122607492530226) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1639378441399517284) (lf 93463857561642) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 138549404860440)) (node (node (lf 85837127663780156267462668) (lf 9297996782744185028662) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933703852041) (lf 1004423677276291154) (lf 48933703852041) (lf 48933703852041)) (lf 2072701) (lf 1135012670153392192))) (node (node (node (lf 1089541) (lf 98960878764056) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 9298240000213807661152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973401673) (lf 76971183144972) (lf 5973401673) (lf 5973401673)) (lf 3359023)) (node (node (lf 1206980094371930122) (lf 6863008536317934354460) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929061901273685835922) (lf 860278799299035172) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709958095008) (lf 90165322678308) (lf 123709958095008) (lf 123709958095008)) (lf 3252619)) (node (node (lf 85771907383428) (lf 1080969471201902632) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 12818513976) (lf 516155) (lf 516155)) (node (lf 16040943823) (lf 945863679390810168) (lf 16040943823) (lf 16040943823)) (lf 102265520603176)) (node (node (lf 221207) (lf 7600923351756606799930) (lf 221207) (lf 221207)) (node (lf 8634058123378647646346) (lf 666607517547266056) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1056863) (lf 1135026963804553306))) (node (node (node (lf 11074183301) (lf 112163071459352) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 74773166686216) (lf 15772016811) (lf 15772016811)) (node (lf 121510733439131) (lf 765693304540315668) (lf 121510733439131) (lf 121510733439131)) (lf 3473729)) (node (node (lf 1140973575) (lf 927827290380369948) (lf 1140973575) (lf 1140973575)) (node (lf 12148056213) (lf 105014367027236) (lf 12148056213) (lf 12148056213)) (node (lf 1990819) (lf 7453250308979743342630) (lf 1990819) (lf 1990819)) (lf 10939293736)) (node (node (lf 13745439023113) (lf 1008923970718318632) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 107758515519556) (lf 565315) (lf 565315)) (node (lf 7986896947) (lf 107757508788284) (lf 7986896947) (lf 7986896947)) (lf 1080959579020197934)) (node (node (lf 1237135) (lf 1135012667535720512) (lf 1237135) (lf 1237135)) (node (lf 1062970472097415308) (lf 8707610875103090622472) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8657969217) (lf 112159850037264))) (node (node (node (lf 13356032135) (lf 138552156323864) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 882810539720867852) (lf 61026049810447) (lf 61026049810447)) (node (lf 68725987057693) (lf 81369766526996) (lf 68725987057693) (lf 68725987057693)) (lf 3342667)) (node (node (lf 10035389081661512728588) (lf 8265123215508996046876) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558569) (lf 105014501244966) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315742795) (lf 1062940778772758566) (lf 7315742795) (lf 7315742795)) (lf 1080953530431176720)) (node (node (lf 12550643867) (lf 7084369478396991160372) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 122609103142986) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056315) (lf 108857557385286) (lf 2056315) (lf 2056315)) (lf 864793393975787578)) (node (node (lf 6510092321) (lf 963883575726948424) (lf 6510092321) (lf 6510092321)) (node (lf 62127843434513) (lf 909801896486076424) (lf 62127843434513) (lf 62127843434513)) (lf 3244301) (lf 8043708236831480463376)))) (node (node (node (node (lf 1138821) (lf 100059182333976) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 1135030265090900064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241853509) (lf 738667308461096972) (lf 6241853509) (lf 6241853509)) (lf 3195173)) (node (node (lf 2885787659) (lf 1134992876326158364) (lf 2885787659) (lf 2885787659)) (node (lf 63225878437907) (lf 882810540257738772) (lf 63225878437907) (lf 63225878437907)) (node (lf 778319) (lf 765702101975515172) (lf 778319) (lf 778319)) (lf 3162467)) (node (node (lf 14161436819) (lf 100060390408232) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026805) (lf 1004423675128807474) (lf 35738222026805) (lf 35738222026805)) (node (lf 16175177933) (lf 97861904039986) (lf 16175177933) (lf 16175177933)) (lf 837759151358033948)) (node (node (lf 88521223348365) (lf 112162400436278) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328513094792527882) (lf 129757338239064) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 14020102025499227553852) (lf 119857706909768))) (node (node (node (lf 4630585349) (lf 1008905279020367896) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 1004384089891045384) (lf 31338833174537) (lf 31338833174537)) (node (lf 48934106505241) (lf 990868890010189836) (lf 48934106505241) (lf 48934106505241)) (lf 3162419)) (node (node (lf 9731940491) (lf 837755297430192156) (lf 9731940491) (lf 9731940491)) (node (lf 31339638579221) (lf 1004400584444756004) (lf 31339638579221) (lf 31339638579221)) (node (lf 876647) (lf 882795692824231972) (lf 876647) (lf 876647)) (lf 3375485)) (node (node (lf 98966516703364) (lf 117653516124200) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564859) (lf 129757338239032) (lf 1564859) (lf 1564859)) (node (lf 16040714415) (lf 108857557303352) (lf 16040714415) (lf 16040714415)) (lf 119857706909736)) (node (node (lf 778263) (lf 9298023806540972556346) (lf 778263) (lf 778263)) (node (lf 112713566560397) (lf 738665109706276872) (lf 112713566560397) (lf 112713566560397)) (lf 974959) (lf 702640708586242064))) (node (node (node (lf 1105927) (lf 13690798104) (lf 1105927) (lf 1105927)) (node (lf 1400997) (lf 74773166751752) (lf 1400997) (lf 1400997)) (node (lf 9224371956933029675162) (lf 81367887446036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178821)) (node (node (lf 3154239495) (lf 1080949679992668188) (lf 3154239495) (lf 3154239495)) (node (lf 30239992635415) (lf 1062954526426628132) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778560549) (lf 8707628905994274553894) (lf 6778560549) (lf 6778560549)) (lf 89619861536784)) (node (node (lf 48932092846089) (lf 1135030259721961512) (lf 48932092846089) (lf 48932092846089)) (node (lf 1614019) (lf 107764958036036) (lf 1614019) (lf 1614019)) (node (lf 1990867) (lf 5906235452) (lf 1990867) (lf 1990867)) (lf 864790095440904244)) (node (node (lf 1826959) (lf 8043708263219759530048) (lf 1826959) (lf 1826959)) (node (lf 131405532717255) (lf 801715504489578504) (lf 131405532717255) (lf 131405532717255)) (lf 3219847) (lf 864770298124697616))) (node (node (node (lf 22541129293829) (lf 1080977167783411736) (lf 22541129293829) (lf 22541129293829)) (node (lf 11745452199) (lf 1004418175020449804) (lf 11745452199) (lf 11745452199)) (node (lf 123709890977949) (lf 8117450179329202356244) (lf 123709890977949) (lf 123709890977949)) (lf 3162451)) (node (node (lf 9731940489) (lf 9298239962830412316700) (lf 9731940489) (lf 9731940489)) (node (lf 35737953542169) (lf 1062954526560845862) (lf 35737953542169) (lf 35737953542169)) (node (lf 16846266603) (lf 91265371176998) (lf 16846266603) (lf 16846266603)) (lf 98966985670680)) (node (node (lf 12550627467) (lf 7084387492795500675124) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177349128326) (lf 1004423676739420234) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8255332411) (lf 981886984287633466)) (node (node (lf 12953329809) (lf 1135020364117164104) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192721) (lf 1062924286098374664) (lf 62128917192721) (lf 62128917192721)) (lf 3408145) (lf 8265105194513416765456)))) (node (node (node (node (lf 1138823) (lf 117653515862040) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 8855446074954330406990) (lf 1368103) (lf 1368103)) (node (lf 48934106587207) (lf 747674507715854348) (lf 48934106587207) (lf 48934106587207)) (lf 3326245)) (node (node (lf 13624254603) (lf 7600842270470639566876) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 81370236452884) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827023) (lf 882795691481956388) (lf 1827023) (lf 1827023)) (lf 3309933)) (node (node (lf 29139004497941) (lf 1135007169977434152) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860085) (lf 122608700391480) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584211047) (lf 107756703416376) (lf 7584211047) (lf 7584211047)) (lf 112161126055964)) (node (node (lf 8117288054694580748428) (lf 927853685638807606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129206509478091) (lf 630578718380752904) (lf 129206509478091) (lf 129206509478091)) (lf 14020102025498287898684) (lf 123158993854560))) (node (node (node (lf 2483200005) (lf 112162400288792) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 105012487716872) (lf 1400875) (lf 1400875)) (node (lf 53332287234073) (lf 7748371182666264117268) (lf 53332287234073) (lf 53332287234073)) (lf 3424567)) (node (node (lf 10537279629) (lf 9297996768450533867548) (lf 10537279629) (lf 10537279629)) (node (lf 33538930286629) (lf 122606552842276) (lf 33538930286629) (lf 33538930286629)) (node (lf 1925351) (lf 90165859713060) (lf 1925351) (lf 1925351)) (lf 3539325)) (node (node (lf 5838659603) (lf 138546787188776) (lf 5838659603) (lf 5838659603)) (node (lf 35738222010401) (lf 122608834625596) (lf 35738222010401) (lf 35738222010401)) (node (lf 1657386792662171728) (lf 5906235448) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 810743601377476654)) (node (node (lf 1319063) (lf 8265105217603160948794) (lf 1319063) (lf 1319063)) (node (lf 130306960629957) (lf 738665111585325064) (lf 130306960629957) (lf 130306960629957)) (lf 2056415) (lf 79169669234704))) (node (node (node (lf 9597689991) (lf 123151745351704) (lf 9597689991) (lf 9597689991)) (node (lf 15906201741) (lf 1004384090159480844) (lf 15906201741) (lf 15906201741)) (node (lf 6510321755) (lf 81369229623316) (lf 6510321755) (lf 6510321755)) (lf 3342661)) (node (node (lf 13892722831) (lf 1008918477186793500) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 105014500982822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892551) (lf 801731998506172454) (lf 1892551) (lf 1892551)) (lf 810737552788455440)) (node (node (lf 84628054252200188107210760) (lf 6863008546213539004462) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1613893) (lf 1004423676336767044) (lf 1613893) (lf 1613893)) (node (lf 16309182643) (lf 891820483728162884) (lf 16309182643) (lf 16309182643)) (lf 1135006073083625524)) (node (node (lf 2214830097) (lf 8265105220901695832128) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998050958) (lf 909801896486043656) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3318163) (lf 981863889644355600))) (node (node (node (lf 40134926082057) (lf 1135024762163740696) (lf 40134926082057) (lf 40134926082057)) (node (lf 1581231) (lf 860277698713649172) (lf 1581231) (lf 1581231)) (node (lf 139103322218701) (lf 990873288056700948) (lf 139103322218701) (lf 139103322218701)) (lf 3391835)) (node (node (lf 3422724115) (lf 1008901980485435432) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 105014769680426) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846250187) (lf 7748542329347709157414) (lf 16846250187) (lf 16846250187)) (lf 13086818328)) (node (node (lf 33537050976269) (lf 918839889179967540) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964805) (lf 6376063056) (lf 48933166964805) (lf 48933166964805)) (lf 16980599003) (lf 105564055601216)) (node (node (lf 303139) (lf 1008926169741606984) (lf 303139) (lf 303139)) (node (lf 102158438020456222074355730) (lf 8707745983091911983112) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3424531) (lf 783712100156669976))))) (node (node (node (node (node (lf 286725) (lf 112160655245336) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 1008919579919646798) (lf 1368227) (lf 1368227)) (node (lf 8929206034056095482002) (lf 1062924286098538504) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3391773)) (node (node (lf 79174032212100) (lf 819740897712603164) (lf 79174032212100) (lf 79174032212100)) (node (lf 1974417) (lf 860285395295158292) (lf 1974417) (lf 1974417)) (node (lf 1008927827197264028) (lf 7231871364596804927524) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3375457)) (node (node (lf 82814444134824463330082835) (lf 98960878764072) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178124558541550600218) (lf 122607492366386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13429788193594314408036) (lf 93462515351594) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 119857706909720)) (node (node (lf 85837127537679366701088780) (lf 9298140896832749518900) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933703852101) (lf 115461539430482) (lf 48933703852101) (lf 48933703852101)) (lf 16846250171) (lf 981890282822516800))) (node (node (node (lf 1335435) (lf 1008901980485435416) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 9298167937122211463254) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 122060220809366) (lf 76971719983116) (lf 122060220809366) (lf 122060220809366)) (lf 3260715)) (node (node (lf 1155085) (lf 8043591149838238384156) (lf 1155085) (lf 1155085)) (node (lf 8929061901273753084066) (lf 122605479329812) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 106390194929471084095471648) (lf 90165859516452) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3482023)) (node (node (lf 99516339626131) (lf 112163071459368) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570810909) (lf 12818448440) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449731119) (lf 891820483057057848) (lf 7449731119) (lf 7449731119)) (lf 1080953531236483100)) (node (node (lf 270363) (lf 8855446061760190873654) (lf 270363) (lf 270363)) (node (lf 8634058124478226456770) (lf 666607515399782408) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 139105000063196) (lf 1008923977362178134))) (node (node (node (lf 13221568645) (lf 963872580610506776) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 1004410478170505224) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825607806998102042) (lf 747678907909849108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3375425)) (node (node (lf 7526974222789667537028) (lf 8855301932278463594524) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 99517816152213) (lf 90166329475108) (lf 99517816152213) (lf 99517816152213)) (node (lf 1925315) (lf 6567806593440074252326) (lf 1925315) (lf 1925315)) (lf 3539327)) (node (node (lf 14429642887) (lf 1008919572671741992) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 891820484734795844) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1974511) (lf 120952453791800) (lf 1974511) (lf 1974511)) (lf 927837191689322542)) (node (node (lf 1269903) (lf 963875879145504832) (lf 1269903) (lf 1269903)) (node (lf 990904631520952460) (lf 7305658325498614562824) (lf 990904631520952460) (lf 990904631520952460)) (lf 8658067553) (lf 918820095554453520))) (node (node (node (lf 13355835527) (lf 119860458373144) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 105012756152332) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 882786895388966932) (lf 68725718605853) (lf 68725718605853)) (lf 3195211)) (node (node (lf 44531361882121) (lf 8855364982673246896156) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 909832139229970470) (lf 35737953558581) (lf 35737953558581)) (node (lf 1974503) (lf 91264834273318) (lf 1974503) (lf 1974503)) (lf 112161125957648)) (node (node (lf 6107389979) (lf 1080976072432812078) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 122608834773062) (lf 1630279) (lf 1630279)) (node (lf 7986896951) (lf 8117513256112264724548) (lf 7986896951) (lf 7986896951)) (lf 1008906383028650038)) (node (node (lf 6509830169) (lf 117661435084872) (lf 6509830169) (lf 6509830169)) (node (lf 44535523123217) (lf 1062924286098341896) (lf 44535523123217) (lf 44535523123217)) (lf 3326217) (lf 1008918476381487120)))) (node (node (node (node (lf 155659) (lf 1134992876326060056) (lf 155659) (lf 155659)) (node (lf 10773132748219717271556) (lf 1008926176989413466) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6241804357) (lf 666609714691473420) (lf 6241804357) (lf 6241804357)) (lf 3490079)) (node (node (lf 9664798854) (lf 112160655343644) (lf 9664798854) (lf 9664798854)) (node (lf 32439150206995) (lf 122605479067668) (lf 32439150206995) (lf 32439150206995)) (node (lf 794719) (lf 8117315080136474017828) (lf 794719) (lf 794719)) (lf 3490145)) (node (node (lf 14161191059) (lf 1080962874132037672) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078618) (lf 105015306551346) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1639378441600868452) (lf 1062942977796046890) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 89620666974236)) (node (node (lf 85837127663781805736230924) (lf 864791188845625398) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 120959097602136) (lf 1663051) (lf 1663051)) (lf 68727732019293) (lf 13691543624))) (node (node (node (lf 872488965) (lf 112162266054680) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 105013293342740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973401625) (lf 76971720015884) (lf 5973401625) (lf 5973401625)) (lf 3457327)) (node (node (lf 1206980094170578948) (lf 7084369465202851627036) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1482805) (lf 1004393987374891044) (lf 1482805) (lf 1482805)) (node (lf 15101313184) (lf 990882084149493796) (lf 15101313184) (lf 15101313184)) (lf 3449251)) (node (node (lf 98966516703378) (lf 1135012667535654952) (lf 98966516703378) (lf 98966516703378)) (node (lf 516151) (lf 14965997624) (lf 516151) (lf 516151)) (node (lf 16040943791) (lf 107758045659192) (lf 16040943791) (lf 16040943791)) (lf 105564055535656)) (node (node (lf 221199) (lf 7896071256936496496698) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 8117233999950018412552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1007735) (lf 1080987066810892384))) (node (node (node (lf 13221666949) (lf 963875879145439256) (lf 13221666949) (lf 13221666949)) (node (lf 12550758539) (lf 122604673957896) (lf 12550758539) (lf 12550758539)) (node (lf 138003542139083) (lf 801722101290909716) (lf 138003542139083) (lf 138003542139083)) (lf 3506497)) (node (node (lf 3154255887) (lf 963856087936204828) (lf 3154255887) (lf 3154255887)) (node (lf 99517749035156) (lf 122606553071652) (lf 99517749035156) (lf 99517749035156)) (node (lf 1089999768120737954) (lf 765703201487142950) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 105564055560256)) (node (node (lf 31337759285257) (lf 1080981565829988392) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 122608700489796) (lf 581699) (lf 581699)) (node (lf 8255332403) (lf 107758045659196) (lf 8255332403) (lf 8255332403)) (lf 1135002774548742190)) (node (node (lf 1564823) (lf 927853686309896256) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 765686707202113544) (lf 1695823) (lf 1695823)) (lf 8657838145) (lf 1008885487810969616))) (node (node (node (lf 7305658333200028598407) (lf 963883575726948376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142112669538808283150) (lf 909832137485139980) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8389369885) (lf 1062930883168141332) (lf 8389369885) (lf 8389369885)) (lf 3490127)) (node (node (lf 10035389081661512728584) (lf 9298140883638609985564) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558553) (lf 122606687289382) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315742763) (lf 882796790993616934) (lf 7315742763) (lf 7315742763)) (lf 1134996725959720976)) (node (node (lf 14698127515) (lf 918834391621746740) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 111063492919370) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389615723) (lf 115454627168336) (lf 8389615723) (lf 8389615723)) (lf 102265520717882)) (node (node (lf 10805813393) (lf 981897974504865864) (lf 10805813393) (lf 10805813393)) (node (lf 62128917192777) (lf 74772159889416) (lf 62128917192777) (lf 62128917192777)) (lf 3293453) (lf 8265069165716397735952)))) (node (node (node (node (lf 1204357) (lf 105557411561496) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 8265105228598277226574) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241853461) (lf 738667308729532428) (lf 6241853461) (lf 6241853461)) (lf 3227941)) (node (node (lf 5033271307) (lf 6641611578635998052380) (lf 5033271307) (lf 5033271307)) (node (lf 92484965266054652776169490) (lf 1004410478975811604) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1843423) (lf 801730897652367396) (lf 1843423) (lf 1843423)) (lf 3539303)) (node (node (lf 1220629) (lf 112162400288808) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 12818284600) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980484301) (lf 97862440910898) (lf 16980484301) (lf 16980484301)) (lf 864780749122306076)) (node (node (lf 121506840682645) (lf 927841584031531062) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328519691862294538) (lf 1062972122370768988) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 14020102025499227422780) (lf 123156241842248))) (node (node (node (lf 1409392645) (lf 837769590141796376) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 860277697908342792) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510288969) (lf 738671706507608084) (lf 6510288969) (lf 6510288969)) (lf 3227955)) (node (node (lf 10537246859) (lf 918836589034422300) (lf 10537246859) (lf 10537246859)) (node (lf 33538661834789) (lf 105014366765092) (lf 33538661834789) (lf 33538661834789)) (node (lf 942183) (lf 891802891542118436) (lf 942183) (lf 942183)) (lf 3391869)) (node (node (lf 1237015) (lf 119852807815208) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 107764957872188) (lf 1564855) (lf 1564855)) (node (lf 8855513644349823500462) (lf 1062958370958917688) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 123156241842216)) (node (node (lf 778255) (lf 1135009369000837178) (lf 778255) (lf 778255)) (node (lf 130306960629963) (lf 7231862342004387381256) (lf 130306960629963) (lf 130306960629963)) (lf 909407) (lf 79167521751056))) (node (node (node (lf 2617319431) (lf 113254932742168) (lf 2617319431) (lf 2617319431)) (node (lf 1400973) (lf 122604674023432) (lf 1400973) (lf 1400973)) (node (lf 9224371956933029609626) (lf 882786895388934164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195205)) (node (node (lf 5301985295) (lf 1134992876326420508) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 1062972118612672548) (lf 65424633258023) (lf 65424633258023)) (node (lf 6912794663) (lf 801731997163995174) (lf 6912794663) (lf 6912794663)) (lf 734172510832263184)) (node (node (lf 84626873552489231146975240) (lf 1135039055815114792) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1630403) (lf 107758515585092) (lf 1630403) (lf 1630403)) (node (lf 1990835) (lf 120952453726268) (lf 1990835) (lf 1990835)) (lf 112162266964020)) (node (node (lf 8191210140627507527822) (lf 8265069192104676802624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532684431) (lf 74770817679368) (lf 131405532684431) (lf 131405532684431)) (lf 3227907) (lf 112159850299408))) (node (node (node (lf 22541666230281) (lf 981902372551442456) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040452267) (lf 105012756414476) (lf 16040452267) (lf 16040452267)) (node (lf 139103053766861) (lf 81369766690836) (lf 139103053766861) (lf 139103053766861)) (lf 3227987)) (node (node (lf 10805715081) (lf 837765192095219752) (lf 10805715081) (lf 10805715081)) (node (lf 31339638497305) (lf 105014769418282) (lf 31339638497305) (lf 31339638497305)) (node (lf 15906726091) (lf 990883183661121574) (lf 15906726091) (lf 15906726091)) (lf 100066497314840)) (node (node (lf 14698111115) (lf 918836590645035060) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 115455096930384) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8255135803) (lf 1008908582051905594)) (node (node (lf 15100813457) (lf 981902372551442504) (lf 15100813457) (lf 15100813457)) (node (lf 12396716465226540187664) (lf 7305793433487435923464) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3457297) (lf 8265123208911926280208)))) (node (node (node (node (lf 1204359) (lf 123151745089560) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 9298167932724164952142) (lf 30239724216359) (lf 30239724216359)) (node (lf 103367511432038939215151126) (lf 747674507984289804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162407)) (node (node (lf 11476885643) (lf 6715425576528734748700) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 945860935041040404) (lf 102816619602099) (lf 102816619602099)) (node (lf 1843297) (lf 891802890870915108) (lf 1843297) (lf 1843297)) (lf 3342701)) (node (node (lf 1946361877) (lf 864793387331960872) (lf 1946361877) (lf 1946361877)) (node (lf 68723570860061) (lf 108864469516344) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211023) (lf 111055640952888) (lf 7584211023) (lf 7584211023)) (lf 112160655564828)) (node (node (lf 990879889489084564) (lf 1008918478931623990) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314784459) (lf 630578718649188360) (lf 129207314784459) (lf 129207314784459)) (lf 16980599021) (lf 131955086876784))) (node (node (node (lf 4630814725) (lf 1008906378532012056) (lf 4630814725) (lf 4630814725)) (node (lf 32438747488267) (lf 122604673761288) (lf 32438747488267) (lf 32438747488267)) (node (lf 1794139) (lf 738671708655091732) (lf 1794139) (lf 1794139)) (lf 3522871)) (node (node (lf 112710479126669) (lf 864776895194464284) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538930286613) (lf 882810541331480612) (lf 33538930286613) (lf 33538930286613)) (node (lf 1990887) (lf 1062939679261327396) (lf 1990887) (lf 1990887)) (lf 3359103)) (node (node (lf 5838921751) (lf 113263388508200) (lf 5838921751) (lf 5838921751)) (node (lf 70922862567481) (lf 6375997500) (lf 70922862567481) (lf 70922862567481)) (node (lf 13577380161132323242064) (lf 120952453726264) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 819750800632234030)) (node (node (lf 1319055) (lf 9298167921729048674362) (lf 1319055) (lf 1319055)) (node (lf 121509793800333) (lf 8707601867903835865096) (lf 121509793800333) (lf 121509793800333)) (lf 2056383) (lf 112159849906192))) (node (node (node (lf 10134560903) (lf 131948912115736) (lf 10134560903) (lf 10134560903)) (node (lf 1351821) (lf 860277698176778252) (lf 1351821) (lf 1351821)) (node (lf 68725987057755) (lf 945837291111645204) (lf 68725987057755) (lf 68725987057755)) (lf 3162439)) (node (node (lf 13892706439) (lf 1080976071224852508) (lf 13892706439) (lf 13892706439)) (node (lf 855784546461073558) (lf 105014501015590) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1892519) (lf 8117369124431514189862) (lf 1892519) (lf 1892519)) (lf 819744752043212816)) (node (node (lf 1269787) (lf 7084387489496965791790) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 1062957277017636932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2072819) (lf 891820484265033796) (lf 2072819) (lf 2072819)) (lf 837769597188259894)) (node (node (lf 4362346525) (lf 8855446067257749012544) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998018190) (lf 74772159856648) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3326211) (lf 1008885487811231760))) (node (node (node (lf 79790579942186610048679940) (lf 1008926169741606936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433745) (lf 1004392886789505044) (lf 1433745) (lf 1433745)) (node (lf 123709890863261) (lf 6272640672762163413028) (lf 123709890863261) (lf 123709890863261)) (lf 3440987)) (node (node (lf 5570207763) (lf 1080959575597105192) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 93464864423978) (lf 32439015923739) (lf 32439015923739)) (node (lf 16846250155) (lf 8707773021182350671910) (lf 16846250155) (lf 16846250155)) (lf 13690495000)) (node (node (lf 51129237020685) (lf 7896071253637961613364) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 14965997648) (lf 40136939708425) (lf 40136939708425)) (lf 16980598971) (lf 112163072270400)) (node (node (lf 319523) (lf 1080987063388209224) (lf 319523) (lf 319523)) (node (lf 1089990970954113218) (lf 891787498379329544) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3293461) (lf 819740897712504856))))))
set_option maxRecDepth 524288 in
private def p19837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16e636185b88c231b1c2dc460f8d8a16e22fec6bf0b71136634b84d889771a5425d41b98c1e06e22efc6110371041e2fe81068023177c00845db8bb600422ebc5d7002117462e88010860b0cb41824307865a0c1a223c491088d110e2488442883f124c20f439386a20e4a1cbc351072d0e461a88390894b123c25244a3891e128a5d2c419174900b61aa802c931f07b44c74c21866a30821b1c35506c537f61038dfc826b0d5409a4e038412380a700c35b1c0137660f58dd89c23173c6d44deb89e237aa6e2c3591b8937262ae8dc89b630d646d84e0f89a6085a6d3c32d1b4d361623d8d8484f70ce413d421b840a086a1f0c49d07c131ee1ac8c7a86c30d541b043af86b20eba1d4c35907510e9e1ac83a687b712741ed43d9893a0f621efc49d07bd0b8619b82e085cb0cdc17243ff86b60ffa189c33506250c3619a830c86170cd4185422f840e08ba152c20b05490aa610582a8880f0d6c203440186b61002114c20704510dde1ab83768853126c21444278936109a16fc33705bd0b8e19b82e2855b082c15642a784160a9a155c20b0555094e104825286eb0d5c1ba437186ae0dc21b9c35706e50eae1ac83aa875b0d641d6440586b61012211c49b0845109624d842488b3126422c44558932115222bc49908ad12ae24b84aa895b125c256437986ae0de26fdc35b1bf537a61028de8834b082c0d24d75866e35d2706c04f0ba9382e0ad8e098d16180e35786028c431abc310463d8d5e18f2702c249061533d60b6819a86f301b42728378931f123c2e784a4922b173c21c846b023e2ebc6dd8cf49077263c41d881905de245241dc2f91075263e425898f05e2249267ac1df062e05840c4460d8ca61832623c1ed1c0930862bf830c8953123c2544363808e0d8a5d6cc4719ea05f46104ba197e22e840be8bac975f123c0f0846b09492e8e05e81a2973338245d1818103062e625d1cbaf02fa2e8a704cba9173e05fc5f94e0782d602dc0cd4e05891e173c2528dad068d380e1ac8501099d04d60258134861f0cd4187462b8c8a18aa1b2c3b106c9380608784049bff010c096801f010d37f6030822e9bf7126424d83fe8537080c14d440386b6043c201483b90760bb442545e58d0a17926fcc043011918b61728145011908ae10384df0455188e067832f0a42172c1fa8db30a82188c3164df7819e09ca188c335062137d619a857f062137ce0b681a08a6737b46f8452f8a6614bc2674df1840202541234def89de080404a8dd5048e37b607285e89b230d442788d911bd7080404c82468cb71a1432d4de980a2086a2ffc6850bfd379e2a385c29bcb12f425f858a9b0313946c04de387ea172c6f0c5210d1b1a346efc6a70d4a15026eec5210662033c13846a38d6e1ae43514ddb8b920d126ecc48f0b960fd4253466b818a02f405b866b00ca00aa6e6c205059a37326ebc34d09a20d7a6eac0951b39374e07286129ba315e42e14dcf8132091231ac6b10c693736026821a895f125c0fc84ae99cb037407c4c9d993a08dc11a8c86993b33941198c9c9b97133c2af85189b93045420342dd865e0b7232bc5e10cad36a61958da89b8f00d41af4dc5813a0ea26e1c3f507d21f926e0c6471b7f1b043164dbd8382074c07c4dbb8d12181e35c86068af315ec2bc84ce845b081c1164d81840e36021a5c333069536e62be847b0b4d36de0b184449b6b14842a04db38a42087c1394db1813a0eb26d7c48f03da36a42538dad8c9e1a3e348868e9b570cbc1768da983da0d226d3c57702ce0c12294c3350b0e14a42e14da589320cd42c485c2834b157408a82a88347068c0dd81a49b3712ec6cd850c93230be417889909b4708cc6d0c2130106185630a85e18d6617826cfc69b0c2d367601780e70155366e34c86b10d2908460fe8210842f07f401c82169b3313b42844d9789de14226c9c35f0a1a35fe32c869b8d5a1a6a6bac14905c532fe0fe82168ccb19943588654826b0efc1b2412f8cca1ac42f44091826a005c097408f8122004c047450f892e12ba085c3590215142e28784b10a1504ae084812a997713b4286410b8a02028c1d54109821604240eb4c19893a14d41f0466b8322065405b81d70212081c063802b032206546ba466184160b2c6bf43dd893a0f7232fc53909d118e62dc85410d7e188e36086a08bbb1ac433245d38ba6197a2eac35506c90396358862280631754333402d877a0d92003c0cf01ca0344019802d183200c46cb8355183200cc00480070006098c65f84ef048a18a42ee866b18f632ea018c0e51b2600b612f802d005e081410d8031059a30422ecc5d90c7117562ea86609b2f095c64a4d9586aa0d8a6c9c035006632ca6c8c3951b1b36343144d8f8cca1ac434c4c19806600bc60c4cbb872a32ea6c6c5dd0cd5187e358861e8c6f18dc312c6ad0c49362e34685f78d4e17da6c4c143028e00aa6c3c145028200aa6c2c57d02de11526c1c0cf01dd3606036822e868f0cac1a34d7f821a155c1544d7d837a07140d04d77837e071c0d0421383fa084a656cd77195a0ac415e8c98995b34641598cac9af727a41fa87d69af30fbc1f28a069aef345465182b71a4135d603481d698f7012c6ba4c0b809204ca5d2c40b082a31ea5cdcb9b174a00bc0198c0a974b2e6c5d2803917312e6e0188037007a2e6a6bac3b506c9) (ReplayFast.packedGroup 6 0x25cc15785bf038207247598aeb15e2106c570836315ba186c2ff812502fe11ac2328a6118f6115c256887e9d83018c1bb4aed813213c41cb4aeb95b625cc1578eb31d6e2ab401e8ec10c3617fc0928aed08322b8409a8aea9d87025c0574ec19d6e2ab401e8973055e32fc26a84d315c22bd456e83bd1cd52b7651d8eb7155a25cc1578ea3046e2b72759caed02a210647598a3a95d729840be8ade95b703fc07e8aeb15b6157619a8337022b04542ae82ac9d7f13dc28c4ead809e365256cc4ef1d5a2b6275eceb9041d3aee1e085d48c6f000c00282470c6e0a7275cc61b0bde02aa75bc25f1d6e2a0453081c10392095456f819b15b205f475c8ebb15b93ae656f8973066a0ccc75c88b29d772b7c4b983351d760bb475c88889d772b7c4b98335066e22b475cc2fd05922b6a75bc2cd12e525e618b89789d6b02540574ead866a0ce427584ed04a6028c5734eab85fa302e2778df0915717b430b48a38332302a450c8a311420c644554ea9877a0d824b9c335066e25cc4ff8ada92e73aa45568eab1d5a2b7c19b833312da0cd44b585bf05fa0c6418b8ad912e6227c12c85a7090625ba754cead066a0cdc1528adb1d5225ac12a8adf05fa2b62152c335066e0a9400b821a9d670d8c5704eb18c3a32fa756cead0666241456e4eaf8aaa3802482c90505da0bc4415490590260bbc4824ead9c562b6c7548aad1d570acc56e4ea99c562b6c6e68a81056a2b72715c335066e27fe2ab82a693e717343f0c1e91c551f663f087d913e20fb43ef47d987ea0fa43ec47e18fc227cc1f589fe942f38cc10947f58fea0fc41f187ea8feb1fd41f38a169d4f156c2e14ea58ae61662751c03d041d3a860e284589c8f035c7234611817e07bc0d040db8b8e184206cc0d901b600aa74fce0506913a760b08e9b8ae60c1274cc5170b4d3a5e2e3845f094d3a560fb850e9d27173c7494e5783d60fac72b4e9383d60fc42544e9188da062a473c3ef07c6239a46ac3e911a9304e0c0818318253a3e436846d100d0d160f283230b920bd41a24e8d82da0c420aec07902b93a2e2348439188d3a2629a80e107bd09c66e082709bfb07b46fe4e4987ea172c2358e489d0f362c0764e5582da3952742c5710b31190e32181889d07087414582de85bb03140cd413f827e0b72362c10d054918fe0a484288c231294362859685bb124c196856b051a0b7431f86108ce3177c3384e819c52062a321c60b0c8539fe71485969cfb071c22b416582ca0c1273dc0ab0be2197273cc5db0c5137ce0628df29cef018c6fc4e758b0e39ce12883109ce3010c360802a9cdf1b142524e6d97e633dc1198cae9cd7011c2ea4e698c06192c1a44e1b8afa386a733c1d307b932c667c8233196139960218e63821204c2730c16f08ea068272fc47d095939760f1807701dd396e1a3818b1cb3182c3274e5781a203b272ac2491be938f60b08e3c82d705a40b5802a9c7b0c7c71e415d82720572729c16f034139462aa84029b0701ec6c14e4f8be21a7a726c0c50a2e068c6f981a10b4e05ac2bd8dcd1c97094c1324e499bc23762723c52707a5391629382708d7f033c29086be9c87058418b818a9c430c947104e41819e03b271fc46d0b8e129a71ec573060d38ee2e483470b3238e634a86489c6f01e40774e3582de386a6fbc1ed1bed36de6db853e8d8f172c3638dd89c67187432e45f39b7e17ca718cd8705c902d605d80b5005538be1fa8df69c5b033c715c3471c0a03b2714c60d0d79389e0b384449c4b137c030822c9c47137c1164e218b920d1a300c60102b1387e0e380f89c3b15c42224e1b8736115a70cce0f1b3e14326ddc1e11b75385e0f9847f0959150e08f81888a7b150c2d5853c9c2b077c709c5cd068d38162fc864e890312046d74dfd8b9e0d1a6ddcdd91b76062a6fbc5cf068e36b42534ddb8a2e03041e646ab8ca21aaa6e7c1f70959371e022821a8c03181c3004db79b4612a26d7c1f3095936ae1fc84429b471a3c3544d938a4e09ca6c8c4df1bf9360e07785fb8bf61502363c5990d8b1a5434446c383e6143a360c05d00be075a307c1b90c1d1afe076853f0bf717ec35546818ae21a0235cc013003e04ca335c0490cd51ade1a68d928c5b0cdc31646b38066368a358c32b1b5d1abe19a8e048d5b02646c8436586b20d92353c3311bed1a961958dda8d230d346e3468589e2373a340c4911b6d0a5e2e78daa8407080c14b420f83fa083a1a4c32b069109c61988270848f08041234245840209121ccc3510731194e0f48d82894f123c253422783fe089a139c33104e509be198826e872b0d441ca42db865e0b6a10ac1fd0429090e1008242853b080c14e429984060a621a2c32b06890d0e195834286830cac1a0435f869a0d7a1b4c34f06d10dae1a7836a87fb0d4c1fe4445892211121e9c49507a5177e32985de8ca3194c328463f8ca618fa319c6530c6517ee32985fa83731a440dc460b8d22182a337c6910cdd191634886808bf31a442fc40118c8a004230ec6450c3917c632285f08bcf19142f345db8d0a176a2f7c6850bdd1a5e35386a48c5f1a9c31741078d5e041a31dc6af0c7519e635786788d2b1ae435b467d8d7219f22fec6c10bf919ee360867a8c831b0432046698d5a19a22f6c6ad0bd919ce359867289771ac425d45d18d62174233ac6b10ce9)) (q (ReplayFast.packedGroup 6 0x36ba1f3c3e713fa1f741f589ee8fb31fbc3ec43e78fda0fc41f38a188fdb1fdc1f187ec86e701ac1b947f18fe20e241c18d5e8fe330041bd8bfa8fdf1fc43f783e707e628723f7c7f10fde0f943fc44f389e6133a3f8c3f107de0f8c3f847e58fca1f9c1f38a068fcb0fc41f187e48fd33c0c1f883ef0fd13c0e3f383f314253c0621b84390f793bfe77f8a010876220a77fc43708722182006c00d14d91c1624e80dd03ad1c0e3818705099d3bf60ef81e903ca1ed277dc43908d631f2568c51f15a13be629684ce9def11c41cd84ad037606fc22b85bb07b93a1e06783f51d0e3762358c5cf0d613bd60f8834a9dd7103420c8eea9de3058c7784ef383c20622778c1e10315390e0ef8e429ddf1a4c3288e109ddb117c4364eeb95662d4a70fc3b31c3d263e24d849d131d2b8e24d849d15c53ba640f842b10393b9e77382b3057a2c1a773cb19056e2c12772c04b1b293b8e0c180ae9dc30c4457346b380ae1aca76fc65d0be22b8276ec0a704c93b6e1e8805a9db318d414c4dad883a2c824c7caaf06f22b0a338c1ed0b9e0d246d6898e87a719c41e94ae395c60de45a44ed795e60de45b44dc5892e1264232846b141d368e6d1853e95cf155c08682cb0555121e09a84970386072c24c8e0d090d135e5738cbe86d70ee46e2405b80b6135c1b54ebb80963aea026c10d009a04c21e0c3c11c193b561de8e0c9d67126424e8e5b814614041d74e458aae0aaa715c3b11c3f126424e83a9002a17526fdc3e910d5377e24d849914e536a606b8e448feb1a3425347db892e127424d87f50fb627e41f589ec84e3173c6d480d70a4e09c26e4c5ed0bc52d6e568834896ab02ac2f685d695ab17341a14ad19bbe1932564ce390b2d29d62058a75153f126c24c8a9e956715546fd44878336121a54fc10f080129ce1ad8dc894d7171c2ce4a658b1205e418848e7864a0c7c42148d591ce23544664a638376387a4b5c09709da3aca31bc4dd06e9187e13a822c8c33039c05844b7812e02aa1cac09709da0e520bac24f02ea0c2a25ac105056e0a7454f8cbe896712d425982110c26039431a8ab2896b0a6431b85d90c32083a113c03d05fa03f4123862701ca1764309829d096632fa006ca65001a0acc533400f89aa00fc109400d94d600fc26a8cbf0c26039431a896b14c6177430f897314ce0b4c118800d053612e425b854b0aa2089c539800b159100364b9800f001a04141138a73096a1554564ce01087e0e5a4b5c97305fa25ac5594abb8aaa11247004ab38532080c25c800f048d2ac626a803f197d2a7e31a8612950f077c72d490392062cdc54884191685240e4ac8125038207244818a6503360adc1678973042a25ae1698a6692072564092896b059e049458482b712e60cd419b833904ae240c57c496b859e25ac5438419161d2636277850c92d725cc19b82b712d626341698215018a25ba4c6c25715ed25ae15b8973066a0cdc19c890292b304944c68ab692070bf44ac896b043e240a456c8ad043e22224c6ca5f15922acc4b982d3066a0cdc55d8a9f059e095c55882fd131a227c0cc8ad104c6164456a4ac995662aec2b18a9f856225cc1698335066e25ac17e82571561227e19a83370666262c4c683251159085619a8337066625ac4b68317113d04962ae812514fa2afc5648e2b0596085253ec335066e155c16482a6842b104c53e41258aba0a2c09284d516a227fc1658a95081a2d52092ced5024a08542ae841908262e1a2ffc017004a031a10ac55d153e102c55141259daa0a2c5368a950bfe0494071828b0bfe00f44b98b1b0462085430d85e516b603d45214b5b80ae053c03f45ff855e27fa092c26316be2cdc01e855d16a20cd419b8cbf0c26186c30b80e50bfe1a6c2ab82ad1636005c012801f024a05ec0c080c716b60ee45a58ed704ae2be276bc4ef0a1a0c7c6f5412581fe04940a7808914853b5619b866094770a1c27443bb877628ea769c0f501113b4619c833305113b3e1088d9f9b3e1422766c0c1051129be17e863694c7298c56d8a6e806300c41ca4ecb80263652764ceab0c5217bc75a4dbd86720ccc6de82889d8f0aec5814ae58b222b92762c2fd15f13ade04a809715f22b6c5a54e77897a1462482c9051201021602c808495e300fc5784db1856e2cda57ac013003e04c2578c21515cf186c32d835e93ff0cd419b89ff16112b8604a80aa95bf174c32a8690942f285c1af4adb866a0ce456cc5010146094a4b9ca6112e52ab627883949503176c30d47eb883a0f443f54a61866e0ce41154a3b89ee36c24b9cadb150239dc5708e0d1cee2b8475b8aad12e600cc1b18a3a92e739dc570897315ea0f0473b8ae106720ccc2a4828906c636f24b9ce7715c23adc5568973055e2b6453083b515ce2b7c572c4d3197e367c65d4adf95ca2b7c5784ad995b23adc55684d315ca2bc44b982af1c1e185c34d850d15bf164456f4ae9803a031a572cadb15023adc5568973055e2ba47628ae515c13b1656d8a811c1a2ba456d8a811d6e2ab44b982af1cee2b84027802d07620efc57a8ae714c2134c56c80391c1e025c759c6130c36185c2ee85ef0d360e5405583ed0a1139de5748adb15023adc5568973055e2b9626a803f197e186c32d835f06f60e245728e7714752bae0aa808495bb186c2f780ae95b72b6c75b8aad007a) (ReplayFast.packedGroup 6 0x222339c03b1ed219941af4399892a124404c84f10731199e33986669edb007c0964cbb8922123c23c847f13f9198e34c8cba8007198c2e986690caa0e4c001835e9ed312542488f689e973d2c0964f6b813a00aa1c8c495092213b41c84f69812e0e4a7b3c04501190a6e2a8829a9ecb00bc0414f338b96129a337c0d70cdd3b6611882d3041e12cc30984b91db1279679989e907d627927b1c55f1df13d8619b85c29ebf17347a94ea380da3a8a409c4e7099d1f263e4807910251f4e41680770fa53a8e27283748f7301f403d87b8823315642e1407f80fe04647514f5d90aa1f5c03b89309cd3154c2e14d93944e0c644de4b2f81ae364a596cb2f165a075a0aec1e905de39a40ae4e9f83d23a7a097c4b7025e0e527adc1e900ee3a7e74f80ee8953172c0f583f509513d662858e4f01593d5e01383ac9eab0c94543413f85ce04fa7a9c521019e360a7a8c4bd098a101400f837489ef13dc1d74f25803200840454e4783d20d1a337c5271c8e19bc139406389863c9202ec08b00ba018c1ef49f387da27ca06cc1bf038e02f474e8873025203622bcc4e70af119be33786309503137427449db83fa08cc02b8a81041d222618c8888935b0ef428c44e186ae138248fc2f905da20fa461c8c3135a0c7c4ed48f5911624bc18f891e918b0c6447a48b9917223123e2c1e30f893d3e2698e3493bf13944ef43d3892a0f4a6c1c3f31b0539362418e4c9ae335c47854f4d8a8a3822270c4e1099d3b7e76f835e9e97005c00f808c9e8f08e46bcc6210c9528267a38d7907c6282229bc4db0a6d3d260f288689e8f35e45094af189aa2bc27a2c387071a2f6275ec42f13b9368e215887a9a13338c5eb82331935221e4888317110d33b6217894c9953172c6d184a6979b13b42778d08922f206c49382ef122d2efe5e68ca91d7a2efa5e6cced1d7a08c45e64ced97ce08cc6764ebd846e08d46484e3390ae217a4cdc99b13d52ab604c8aac83eb07d41a546158c2a083a271cab11c661fe222cc4e304f208b2210c42108b135b65f18ca7046633a24fcc9f9085e2172673c3171ad91fd62e587f497932f2467349c393860be442a4bc99d7a2f245dd4ebd846a08dc6454ce799ce328c1198bde979308c45e449d7812a3af24dfc9bf13ad35c62e5868c9adb058454349d98aee11124ebcd6d1ae1272e26986b29393079438449c593ae27244e289ca93af27641f789d68f230f443c84f438b9a0d227a0c4d5142d266e1f489e4932f266c1f48996934f269c1778880938b0fa44e24efb823e3bea79fc15118a93cf62e6853b1c271aac7094f3b837a073407c49bf9ada07940ef880a917326fc18c8325117126fe4df831711e53ce606083c89c5338a42cc454388de150a464c31b063a23223e1c319064a1f0a3e2c1e503b61f12689cc551a260aec64d4f3783da12a279ac6950b253cce3f287d69e6301040444cb9977a0e0c65c4f2f8032009c0634ae980262ba24d9cc05136634f2737cbe31a7a0e0c69a4873824e066a42bc87310ae2172439c3ef07ca21ca4f0c46d1cdd26c6146899e918b23144d8831f13c13cb618c88b69e57043c09648b5863222d2794c55705513c9e06e83da93c716ec18789e29b4300cc6d04d6d83da07840f3880293c713ec12947f18fe230146b0837f1ad926ce0a78c76918f278c463831f13653c561ad8f14917b0c541908323117935c642881db118935be6b08d6f081e35c2789c0250259017e02f814a90af0fa442b415b88d6056a704c4db09d106b6235811f0872078c03c83f10946382434481ad1e253c960108374914704344514f23897e131429b4f21837a109a78fc2e305c205141164f1188de3c4278ec29f061d3c0e103820b05c1056e0ed84a50d161a2430186071e06056a321cd85063e05843214ef98a623be2704c46b023e128c70481589e370c641834f19809204b278bc4270846051c1ba435b86b60d5c2114e0b8872079c08f8e0b175d3c566c484289e1f10a478784229e27181c7794f118b2e38a671481889cdf39bc752418d823e06326bac29f1ae905260a482de9153047c09088a8883f0fe420f4f0f82861012786c1c505bd3c2e2e584a893af0f944eb4db78b9636da784c14905c9285e01f8a169e0f34ac5ef837f1a653c160ef83250d4919f633e8648831f00e40c78ae0834f00e4056818f9156084a0c6c18d034e063a781c1ad03110006000835e9de301a41174ee3904224b4177891a9967208421c8952976f3b8c659838d070e2eda659ccb307162eea771cbbd197a0e2465a49df80da08b24ecc9d907c6277a32bc0570cad02c600a801d011902b605880030159195e01a86569d9f018c31b46578106195c3484e9d83de066a335c2070cd52b461f98ad09d23134c76744b58aa212d2113c2b9044d1ade26886b6801b04940064e87812a3b8a30cc02f0c3139860f08e9082bb078c0ae4e2d83d238b2279c4db09e539060f58e869c7f11847784e358072084a717c4d1197538860f48e409c3707ac7174db3866236ca3fcc4d50ff1361618f8e9c9abf077c7104bfb83e6398250ec1e11c7d286623b8e1a8d0b11e471a420184021a124f7c4991b091fe601f835e8fdf1fbc3fc877b062e1ca23fcc319064a1c523f7c76d0f1a0c7c38b47ed89b6170a30fc4df0c3d1b1e23686c68fbb0924532447588ea))) (q (q (ReplayFast.packedGroup 6 0x2e5a023c04715a604f412f8a7a827b0e4c5ae836d0076375c32e85f1027a0e4c5ae8503014e0db401d8dd70cb21a6c268804715a609540d88b00876b011c1308ad286db011c569836d069e2d721c9c04715a60d3e0288d94851f126c24e8f7480c3137c2744047808e01847728b5c80c3018452c839309aa285c11b8b3080c3011c07a836d1706127426a803f008e125c24c806116ea3acc1dd8b01172e0d7c32c869b089a365a030c36d17061274767806116d1011e02383d716b906c60718b83092e12745cb83cd1b2e370c1f68a06827b02ac570809716023acc5ba4047893a0ed452c8a7b00723b3c5b48e6b008e2e0c53d8b75012e0f441e5813d015617a42ee8aad04b22c0209ec497093a038c083c5490fb1011e1da8a5914f600e4023849d1d9e2da41a781fd092e12641c78eb31c3e2c045cb8b83012a134c27784731c1e152c29c8d970d321a7407285ef048e02ac05780e302c21f6c04583e700aa15dc2e8844503620a3c09e83fb020e19fa2a5c3b514b2127424c84e189d212f405883ae88e7025424b849d0c36185c2f7869b0156365c071844d8a721f62210c3d1070210744f643d795662e342058b9087ab39ec34843b5876a126c24e805700b23b5a1daca7b0b7a072c1ea8b751d662c0404a8ab3171a0d4c1da81b1020a108455443d594f616f40e58351012e0f545ae8ab3171a0ed40d8810515520f5c210cee116290ed601c81fd0bae17b41da43d7871e2aa4706825907950f5601c84d507261a4432e85f1076b02ac0738b8280c30f443fc86550ba6177402d8af309be01841168aad04ea2c021c9c49b093a0dfc7ba8b6886db12745c1837b07122da47678a58836303fc07e8b151bbe2e32063c3b50096031a0c4c4d50716285a0bbc1ef017a0682044c189095e02242d98495092206c40d585ad02ee27541c983d514360f5c23f88e306da21c21ebc08916710f560c48089092a12445024393895606220bbc18902ee11cc25541778b5a06ac0d884950b6602240c4850f095e12ac2388177139e282c1b6886282ef06240f98089092a23620b9c17702e50dbe0208f6a8313123c24a808913e20624044836f1b2a004c31b436f892a123c0448a4913e106260448f571d9e2d1a06fce810b2d024e0bc8589061d0226049848f0112124c43c80890126124424784931446037c4758189130a04841c98a2713de3944517836e872716342498093091e02240c480df11d6124451185650aa61a1450641898926123c06f88eb0f4a1e9c2488a230b6606ac2d685630ac23bd45138ef913ba06241c986bd0ca21a941ccc2f912990e4e2cb859508b6140c506839b078a3b941e541898926123c2488a231b4a364a06fc493091e1e943d38491144616cc0d881ab0b5a037c4c285630ac2289c77c8189063e36944de40df8926123c06f89dd066616cc0d881ab0b5a0dbc513832703110dbe249848f0f4a1e9c2488a23091a15f47b185c281bf047c0bd8493091e124451185b3036206ac2d6833b01be289c2b1898501220bd454640df83120c9c192831f0f0a25fc3c189af0ac23be46d240938126022477b836108ea16cc0d881ab0b5a124c25784ab08e6037c4e388cf10b227ec1b6c3250311037e7608b4681270224248849313ee21dc21d86c31d2a23a43f9811f00f22a946ff8a54811302240df81cd03a60374049850f0922123424787f713fa0fcc514852b1cd2109c20280171b2a14ac02e8f56812702240df850f06de022404981d3039a12342e180df06ae0db4247879d0b01037e212845107b1024e1b7839b07b20db41ab80891dee074c2468e6901be03740e6848f0b861614049842708960f1c79884cf1eae1e5a1b7c089039a0f5c214418988de39fc2a140939b2a00642674089892a1244249848f0312108429a80890a96155c2aa8423084e0f540e281bd0a1e27f443f843b16e22e24588810507fa19dc334839907262bfc04989e281130d6c2968f0f06de02246ca801909c102260448ef88843062424683dd07be0f6c1b6836f084202241ac848d099e13f41ce8f710a1e07042e140898922123c00c879501121eaa210c3591b2a0d8400c896a874b0edc73e418983120f741cd836107490f6e734855508990e961ef836f06da0f741d2839b06b2123424783db08422d94226c1cf084d108624780190f3a1e3c044ce9501123d5a1edc3590aaa112426784ab0f3906261ed855506b614b42988189099d0f6e7508422831316ec2478189038a06f4287879d073610841ed4189803214ac2e085bb091e10a421383d51b2a1e7c77b87970f5e0fcc7ab86eb03121c1422680f5078d06262478ef70d0a1c9410582090376286418987090f621ddc21d81888f3f1e743cf878f1d2a0fcc3734b658b02170a0b9c173005529265a3836316ca0e041c68a4896cb2d941c18a54968f2d1c5ab837b16c92d1e1c08387168d3b0626e8ec11eaf3d5c5ab838914a93d5e1c6838714893a862dd83d51d42109a790cf210a1d39f67ab84ce940b11f45024b39892a1244502496b873a133a300c3d907b616ec73e418988de047c0c441b592d6383a0c4c1b1035606d418f81890c020e2459c45818b0216142674f7981ba0f7a7bbc493091e28327bac4dd06e13dce2958e08825b0064014812c9e2700547894f718922123c5074003892a12440014f6f81c6) (ReplayFast.packedGroup 6 0x132c26384c10e0610ec3c945db8ae217662e485968a770fb46cc44ed86f60f441da8665072910460b6830a87fb124c24883fc86b335942088c7286af14ec276435586aa0d5c3f883588abb0a7c17043598bb20d64601835718021304274855d0f2230122ecc731098228ec37280770df9170626885091afe1a422aec35706b215722dfc3e9195116ce6c58dd88b47048c788455d8a560f622a7ce570be636a22a6c0e11831152e2ac83fe8a770c940d444ed835222f44bc44b98b46170a259c3e9126511f618c8ea488e70bd4175891288ab231c22a88bb064a270222ac3171189113665a8cc1082630fa1fdc43914490f9e2aa840487af157c26743c190a60c7442143bb864e26d21dac03b06bd0e5e23e84aa872702dc78943658076025405585e90be2039432e824509620d7a169c1e108c2129a14ec59304bb1a8c29d408582aa021210ac057046a2baa0ffc119080903c670280ea80ab058418f818a809f2d0c02a8005038207240278aa3033e03c40be818114ee04d45c7419f833e04d40cd40f181e207fc10a89730672225c10f888483ff013c55182c305722b3453e8b0e8353228445e88c91165013e0788055000a013c6f48acc81f703140d0404f866a03c419b86c5161e0154002804f01f62e3c76a813506ca2e4c53b8b6f09a600e40ff40fb80aa0014706833501e20cdc3628b0f056e16fc0e081c908b612b40d4856501f615542c88b8708aa2e4c1e083b314ee06845b781830882229a0d4c055000a38342df8e9881f7116c2b289890aaa117422a898681e303c458780fb05962a8a07dc0fb171e03c4587855d08222e1a07dc0f1161e0abc02a8005066a0cdc09a855714fa29dc1568acd002e00b41b28b9304ba2dba078c0f1159a0b340788acd04be2a8c5a18a7702fa07040e4819b12e6073c19a81d3066e0ccc59682d30ffe22bc17c888681e32d0c02a8005053a2bf407881a9154600f409a8a77012a03ec25882268353083402a80051daa04d413240f181e20e4c0d4803914ed03c65c781c116860a7457e82fd066a072419c8aa3033e060407841a996860a7457e82fd00aa00144b981cf0b7e074c0e081c9078238342d38b2d018a06a21c9c1c116860a7457e82fd055e25cc0e781d303920e5a14ec29d0072095c53b434d877e383214ec339066a2b645b7825917262d0c15784d315ca32fc5c7861b0bde134c02a8005026a29dc04b839303fe2a8a12ec13d16f5096e071828881e30f5c44c405580aa2e4c1308acd01e22c3c01f84d500aa2e4c5a1825d069a096c07dc2b7197e184c31a80e5012a0bf412384b51bd612e45c38b6f053a155422480fb0809097656680f1161e2d0c15b8055172600fc4b981cf03a607040e48a7704ba2bf417e83979db22cb21a6cb8f159a03c458782b7007e13542df81c9197e103c20d861b170e2a8c2f78eaf1d0e115c56d8afc84b7096457e40f18aba2e1c19a8ae701e1015619a8055161e15745738b8701e3104c551405584b603c402a80e50c26134401f834d197d015612d805501e10d4e1698b2c80ab015457e84d1007e0d3465f86170d36096c053835d041a240c4c68b4305fa164425a8deb171e2e1c55d8b6e869b073c0e981c103920acc596425b80aa2bf453b825b159a2d0c75582b701ca184c707425b94ee00ec02a8afd04b62d0c0be8dcd1545096e7648b4280ab015401d803f14ee096c566405596860ce419a8ad916de134402a825714ee07fc12a8acc83ff025c27682b71c1e3864309861b0bba17bc1cb80af087e0c7c75784b5170d01565a18339066a2b645b7835d154603f415c8055014e096c481405589a20d344b981ff14ee025c0be80af0bd217bc2e8861b00aa015c65f8a531ece2b320d4c2d3113d03c612f8acc81d703ac0d480f0867f0cbc09c85de867b21a4194cdfb10c50a862e4816308ce2a1a14dc0d113e50a6625f856481df087c06785210d4e17cc07742438a42172c25483f50d1904f6269813c8447041414d400d801a297a107c209040a0992101c3c709ee0f32054c039197e22ac05441b59a5e350c2098c60827b00e40da412589921462081c63f13be3c2207fc2a105bd001659b8299055e040c55f8973066a0ce40028af915b2096412b8b4b16be29b427684d31c1e3adc01c8e190c3616342f78393015e2a540bd831f0596227c09e8b1a800b0a641578103157e25cc19a8337000a0bf45848115024a2d4475b803906a62b9c2ab8b1b152a0ab4118817d01fe005c00f820f13b6186c52185ef1ede02a2002c337066a0014584811516a20d4c0818abf024a00e475b8299055e25cc0ff8b1b0462083c309861b01ca090c10182230bb603ec2ab82ac8407040c55f8973163608c419a83371221001614c82af02062afc4b98005163608c41698211096212ca002c299055e040c55f89730c2618d458d82d31db20014101429993fe040c55f8db113fe040c55f8973066e2c6c11882d31201040e53e8b09076a28c44b9833506520cdc1998b1b05a6097c536826104aa0eec59b8b5f15f2262c1588eab067a0cfc13582690c4e17641018299020604042a7854d0c1d0f5e4b98335066e22b21dac3b514fa2c241ddc2551d8a2cda1dacb1b066a0cdc19c833312ba257c17688f6872700dc0be80ae86db134c6cf8f4e83630c7c4d5413d85a62c22023c047076a)) (q (ReplayFast.packedGroup 6 0x10146684187840a037c104850304ca0c4c17d8207030e323c09a8c8709a20cfc6448deb0efe1ab40728f390d32322c29d86e2867f006c26684c909860cfa0c3c01b09de0814104850304ca029c18982fb099a082c26482070986134c0c38cdf026a3364558861301ca37ac66d833f877239f20c3c31301be1e1c248820b04120c2c0af830d0ada0bec0a683b708861a0c3068187044e034c19f86fa876f154453784b486871d84192871284bb1cbc192870e8317037c0a6825d0316087c1a1425d84160824185816d061a15b40778313040a1d843b2825d0e25062e10380df0686062c1748ce28687082c104830b02da0c342b68313040a1cbc39a870f04bb077c23382a10eb238ea0c5c0df05f60c4c1058209061605b41038cc902be05340c587170e46172417683430c9e191c3228dbf165e118c3568e1c8317081c1028c8504123324105830d0ada0bec06f818b19f211bc67b825d0efe0edc1de8cf119de37ac6e98ab084bb077c71d418b88de081406f831304160824185850304ca029c0af818b0f0e17247aa418b840e33dc10280df0626082c104830b02da140c132825d014e057c0c5868908230304245425d814e0a84104820b0616071c18685bb029a18146df867b165e1a043c0838f07b9037e14180de81df082c10382091e1a0c2a06fc14d0416081c2578709050a104406f86ef0f6607ac1fa85cb1bc212a43868077086603bc3d481490ed5037e2088f25050a037c376814d0416081c307870b0eb601dc17b8bc305c2087c3b440df882212bc38485fb0b461ba422f8571029a14842e382050412183c36a874903ce1b9c12e850304ca029c06286d702c6037a12ec25d1d09168e25787091e4a10442fd85c7050a0814103820906261b842b986a90d8e168c1328503024a0ef423c86d703c20c7c0b08e2913c2106464e8be88b4717ec18986e10ae6171c30786d50e921b740f386e7018a1b5c0b085a28d8f0814103860f0e9239b2354c45b08da1b5c37380c50d8d17ee0a685210b8e033c0f583f51bc2376450e8e9708b61aa405385fb01d91aa60a680cf0a42081410482650a0614fc35485f91cba1c1c37886c783e2394a208c285095e1c240a6820504121b6439c873b03d614841fa84110e5a1b1c38781f10ede39043ac8ca88edf116c22f87350e6605bc07d46c78ae60814104831f08da05843638dbb0eb3140c76e441187ea053410582090822378c50e870e8e9f08141038209199208cc649474d80ee1c323a4c20b04121b7418e83270dc2104436b47098f621c243a4874b8c1e1d623a4c20b04120c74193877708221c92384c6eb0042081c00c87090e8e021c5e247478dd61c24010820500321d1c0438bb48e131cdc03b87088e8f1cdc0108019046208cc0438bd68e8b08d4646460f9dea082c102812d059d0b5e197820b040e082468c8d0d19e60bfc16ac30105aa0b5c30747439932328c15a8c3a8e831c9418b87768e7b1b8c37083170dad16fe0f685be8e631cc43d584650e491cc6235845d0e4519fe0f485cd0cfd1cae0f48f428e0b11fc6bb414d8e0a0532388c0770df51c161408703898613a2379c471075d1b6e60e8c1504662e722d4c3191c8d165617c8f5a86570aec0c2414d8b2a0534107c549041d0536395874f0e061d0c38287111abe193c2fc860b0b2a0a1c36d83250b521d2c0ef832b014e3cbc150874906263bdc3a0874702c212540688185037203a40a686f28e5716542d4874b0e0a0814104851304ca0a1c313c3971e5d16a638287110b2a1c0c3a182050412173c313874f0b52144c3a08265014e339c22d84610b4e15f43a446278e061d0c2e787050e22077c1058209064a11b4313874106260c343a4856d054238ec0538503041d189e38187430e0a1c440ef8627014e339a382c5950e8a1af60628515041d189e2ca87030e86083c28185130e9e0c642b98e3a8b3b03145fd45958e061d0c2ce874f0b2a0c9418c87110e621d022cac74d0b3a1d3c38187430b9a189c38887310e821cac2b985950d7a19443828ad48c4f16743a787030e86189c3a4876f0e79189e38187430e9a16743a785cd06261d042b9846f0c4d1dbe35e86511abd1cf623385da8e63082c10484108b3b0814104873d0b3a1cc239fc517018a083a39ec70305111cc613285170e891cae10282090a06099406287448e071c0c382cf030e7e1bcc178872a8e071bcc381802100320a0c36d80870e5601dc5eb470384160814381873d059e3bd409647038e061d0418d870482af078c03b81568e0b3bd438847038416082418581bb06950c4e0bc83128b53082c1048c208b3b030413f87448b3716742d4859a8af3006c2bc8de68ca7194c74946c594c601c411c46bf8fe21b1435f838706fa2ffa2c3c01b0b06161c40946fd8e5a1b84372c07b0edd1b1635f8bf707022fe235fc385071a0e2c6ae46a588ca11bc2358a2a8d470c7c4c0468d985a355c0bf8c6a8627082c104858906251a260ef81dd0dc5166623685988d0b17345ad467f95a23d0a1adcc9f19420f44651435583d6008e1fa86be80370d6c011801b011a0d52332c5cf0cc919de0de834a8ca7362c32944a58b8e1292334c2571d1919967778f368c4f2b246af45f39e6a1a222efc40d1acd132e2048c70898f0c9415044c18b9a15021adc35b085e10b437e435b86b6) (q (ReplayFast.packedGroup 6 0x89e06f878d0b8e15cc0a68267040a082411082650a063a9435d86451c4e1e1c0b7822702ee0a72113c0df08f21dfa110c0c50efd03be05482210e521ec411381ed029a081410480ee84bb11743d64227818a1e82110c0a90b92089c32486950442097418680c508d21e7219fc205040e32c212ec0a90b92089c324869504420974186c4690e49097606f80a90b92089c32486950442097422d864b0c42082c1038d7d061a05dc16f816f029a0c4c19f821f0d890cfe3b3845f0ec90c4e17c82ed0ded0c36102820904ca037c0a68267053b1524144425d829a099c38787370ede1ccc0f786bd0511089e1a38dfd139108862e480a9005a165c06f814d04ce15c42b987750e2a05bc3b886bd08f2057e3088288826f03143b840a9805a037c0a6817b0fde02a409b815f035e05843b6872d0eee357c23686470c9236fc34a85d90b6209cc0ddc21f03173c0c3af415f81be00b40bd87ef015204dc0af864f0d76357c3b687890ae6171c236859682bf037c016817b0fde02a409b860b02be190432386b51abe0814104876d0f1215cc2e38e610eb216620afc6450c161a3c06f802d02f61fbc0548137029a099c10284c903f6081c104815f0d9e1cbc3b687891b0a38f42368a1d1cc208fc7798681014e062c01b80fd0f0e099414485190f16038c1f48ae10f0217a41cd85d1044233c20afc60b040a08246af86490d2a02ac3bb846d1cc2029c132850314d504de054802d026e1c0a0a4c14d04ce08141048ecd04c904de06f817b0fde04dc3b6872d1abe193c322846f02921a043ba8471050e04b610282091e5e04b209bc0df0156057c0c5846f0e5e04dc0a4418b81be081410480a704ca061e28a877e82bf037c1438688829308141038cf7195e373c1198f2517e504de0b080550c0a19ec70e87870c1217dc0bd814d040a081c23882870dc63cbc06780e9183e08cc60b40ab88de02aa096c54904c902ae6af86490d2a17240b08205041211f43ac8a868153037c016817b0fde1dec054816101be1e340ef814d040a082405587b10b9e2a1c05380ef84ca140c07287b30a423cf2072c5150f4102ae05480ab02f60394143816101be1e3410284c904121ecc2e68e15150e193c053864504ca146477b89d90f5903960a680df04ce0a24377873b1e4a1d34102820917da2fcc2a4826507723cba055c02709921e8c05587b101ca354c6ab86f30755039639d817b01ca1bbc792870d00ee04b408f8ba881cb1e8c14387b307ca1e62055c0df0f1a04dc6fb40a982c2037c3c681df0416081c22d80a90ed6052407287b108c21eb43d080ef0f4602ac09bc3eb07d21bbc14387b281df116c01084c307360ddc30040e58416081c25681bd05bd02ae0a680d70a4e0cc4105820707a604dc16f40a981be1e340ef873b029a081c10f82ed19e20d043238dbf165e1e8c23287ad07361e82016c0df04160824189830d061603bc2b6815f037605b4054878d0e761dac3d6872905da00b4055818b088902ae34186511c22143c3d8402d829a02a439d80ef0ed6087c06f878d04160824185816d0e520c4c3d681bb05f60814103838f005a09940c383210316089c0558c8f069a039434c8e2f026a321a055c22705f602ac221418b88b6118425687b0830f081410382091992321467c80ab9bd6134c0728662805b0bec054873b01de1dac104838f029a087c06f8205040e098c0168cc9190a307c6f58ded015500b6054873b01de1dac1058209061605b43948263071e053410f80df0f1a08141038321030e31fc60d81830156334c2f7802d0c362ac466541878152037c3c682fb0e7603bc3b58263071e053410f82ed040e37ac31485ef030e3074055c03901561e820c3c205040e320a054c20b04120c2c0b681bb02be03bc06f814d031609741a1821f030e1c5c17680a9053a082c104830d0b760c2c0b680df0e2e17241c78313038e122c19f814d074a0d243238dbf165e0f7439043a583d2104436b433f840e33aa14ec323029a0c4c391821f04c60e9419f829c874b0c4c17d84cd041600a41028207041233fc6448ccd19b6134c27783b7080a33f2054c0df04160824185816d031609740778343030e1c5c176814d06261c8c10f81bb02be0c342b682fb040a0994054838f074a0a76256872508be0a5c33e8e1c8153081c60e871706460534391820b040e082414e834d007212a46668cdb012a37c42588523096a02a422386a70c661a0a254c039040e08246f580970916334c0168ccb15ba2ac2245c4630e450d361028207041231fc6f58c88853b1c8c10282070c5217bc14e802d069a118c647434d807202ac38e429d8c5217bc264829d007202ac2a48518853b0814103820918fe0a74643402d803200b214ec03b1d69061e0a680df04160824185816d031609740778343043e0c342b68313040a0c94193878708ce061c1a68265064a05343bf85150f1614842e2829c8157053413382070412145414480e315c202ac04b8ccc874b006c26684c909860e921a6c263044f0c4c17d820b040a081c1048c9119c23354681833f19fe13c404c8deb044e03946248613069a2ac467d41878626037c192878708ce0c9c077820b04120c2c0b68343040a140c1328443030e1a24060877e88870c4c17d84cd041600a41028207041231fc6638cd309a604d4665803f096a) (ReplayFast.packedGroup 6 0x17406b8205190a00b42c680270412099467c84d30a1a1a6434f85dd0c3a2ab45588cbf19e233bc01980c701ea2f12112c20b040e02ac66b82910526017418082ff029a08fc1208021091e0cc42e78dfd02be193c32380cf01aa182c2fe8569044a33e41038205190a134c01081e100ba00b42c681fb1b361b2c0a486d0844b081c1028c85005a07ec28b8263183e00e43688b5482bf37f46e08272815701740a6824100420784247802d0b1a0cc4105820503f609ac134822504de325c15080ab0b9e37f432382d502be058418185170d9617f468d856705af134c6cd42d59bfa191c320814d044a087c01683050aea0b5428b873285ab082c1028c97005a16340fd8d1b09a61b346cd42a1829a087c0f0848f05060a1439c86d90b960fd416b426f829a087c134826b091e0cc417f828d05aa173c10882850e5d07860f681eb03c21c5c14186d68423173c2e581bb8f160616307875a80433c0c3b3805d029a082c104802d18421ddc11f818503760904369858d00420814103801904c61cdc10f8cd7190a33e41498291051a08447698bc48423134c0a6821f03f600cc65f86130c2e174425d869b01aa016429285690a0e36cc31984d8837705341038c1f043e1cda0c2c02d040a082405382650a2e1e720afc20b041200b4610877102c21c720a4c207040a32141058cd7005a16340fd82090a2e099467c80a7018213bc26981850d92143407e803d01171a6c2eb40878afa1cc202ec05d050a0174016814d010e1c3c39b8739050614842e586d907ea37743188dbf0d1e1a846ec82d30a7e116c39a85030afa169a043c05d041608240168c210506021c3bb8725011603be18d874a8117081c10487471991021e02e820b041200b46108283010e1de437083f50115021e0108019010e0814103820901de2f045d88231179d03b630780ec81df0534105820704121d3c3078f0301da087c663828d0dba01dc37a40ed8e260c6c3a8408b804208141038209003232546678233010e2f4a02ec08b0f120174072c0ef0efd0176397802d029a08141048019050e144c3718265014e153c3c0852b00ba1df403d83f117a5022e072820b041200b4610820501160c5c392870f03da173c0a482870a261cf413280a701da0fc438c40ed829a033c1028207041203b464a8ccf0bee08c4326834882930394045831701de1c72045c0e5040a081c1048cc919260524392873703be08c41a0864f0c16022c077879c8293053413384c303da37f4327860b011628ec14440ef81be00b2045c209040a324c1058d05005a163429c82870a26099468780a709a6142c34f861d01161c3c10881610655022e104802100321d3c0458bd081cb082c104802d18421ddc072814d04ce0a241058209005a3084396814d0dc2033c38a81e1040a144c13280a701de06ec137412d8c9e17e437280e881df053437080cf0c6217e437e80e881cb082c104802d18420a1c3b880df8a2e0522055c14d043e1cba054cdfd1c8e1baa02ac089167d00b612e80e5005a037c0a68267040a082414486bd0a2a1fbc13280a701de015438b87290dae172406781e9068e193c2fc815e80ab00b40a6826701be0a2407286bd01de0814104851504ca029c3f7853901521a2402a877b0dde058406780ab025a03a43a7833f15da08866c7850a825b037c3c6820b040a17d42fb86070c9a06141a0811705e60b3c3ae40ab829a015437780cf005a1dec06f878d0d12099c14480e5040a082428a8265014e02ac07485f50c0e119472140ab805a0154377814d04ce037c14480e50d7a1d34077405581be00b40a682670512039435e80ef01561b8c388814d0dc6033c3b68689040a099c10482890a2a099405380e90bea181c23780548157037c344802d029a099c14480e50d7a03bc10282090a2a099405387ef0152357c150864f0bf202ac37080cf01d21d3c278809915da363412340ef81be1fbc397873b0e5a02ac38740e581ca097406f814d04ce0a2437380ef0f3a1b0c09640ef87e21e3a072c02d01be0534133825d0512037c0a687a10efe088437385c91c5a029c10740a9805a037c0a68267015203940778717061a0a2414ec6bd0efd03be07780df0fde0c340a68267053a0a22186c1f3004208142648209017a0a1c132851908fe1c145d18df901f103be07780df029a099c394825d05121af43d040ef81de0976143870281df172406f814d04ce0a24077870f0dae033c0f48e470c9e083c2fc80a702bf03a403b86f081df006c79284cd040a132410384c30d7a11d473e8cf119562fb4119873281cb00b4077815f01ca1ec418c877681cb057c06f87ef029a099c072845b061a0a240bb816f06860c6412e43438ef6117c3ba430d81be1fbc14ec6bd04430c343d040e582be037c3f782050412088435e829d04ca0394186c3190ee10a763d08319026d08860af830d01be0534133828901be1fbc10284c9041202f41328519044e088418c829d0f590c3639d83190e590a7618c85771c4e1a0c32882971e061daa110c6f905f2061e21c867082bf037c3f78205099208243c6876d0f1215cc2e3815f044209942818187050e146411387871c4e19ec35a8592844f05bc23c8176830f05341338187051103be054802d01be03bc3c687170eda1e24113815f829a099c22d845f0f0e1dfc0b786bd02bd))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc1818a0e861b10ac21c8864860b2d642078b8a8607118c50a430196f2103c5a742ff88d2117450842db9dda219a16cc49709320b6450a8a0f08ce237216cc2d911c2117c46d42d988c211b450842d789320b5c235845d11b50b5e24b8dc511b90b56237859685a714c42968290854322d445f429d91ce200418c8802852f19dc171429385260fa4215842710f50a4e215842710dd0a462b081e0851b136c7658374821b0434165813084df31f45d28c7482f305e42c48f1c83e309bc72889ef129607c449485631216117440e82f5030d07c60f8827d1c9a2502137c481129909b66048d6b071235ca037c4c309be1374037802a8037006c1eb426b80360dba134c01b0b0105ce00d817282d7006c0b540d98036036212ec01b1c61096e00d88128483006c77c423f803613ca112c01b0a5d084600d8e70816b006c05a420f803619aa102c01b1ba107ee00d8dca83f3006c6c341eb80363622015c01b0055078600d84ce83770c947828e390b35062e2ac844b080d009e01383c8830b17242d441698a4213020afc4d109d9052619d8356826f126c1ed41338fca2792096c1e91ebd03fe0a080fe82030ecc75f408981122a72077c089169903b60448a4c81d302245c040e581122b1a06fc08914e103560448b8481a702245b540c781122dda055c08916c102a60448b7c811700e44eb408783b6150a03ac315119100b60b48872804f0f3423c83ae803301c411d4009815200640438027015200b438180090a2636e41438285040a082413280a70f3615dc0b3848f0a7216340a6833103f61b9c3bf86d10e66033c0f58dfd0c9e191c2fc81b90c8203a46d3830700ea01cc19f8101047e022c28540a980121cfc01640878412082c0168c21001204dc1058209005a308410280a904c9009e013802d040a082400480bd04ca145c141820b18421dfc3b883150ac61d5a02ec47b02ed009e004802700ba1af4399405d80ba009c004829d0416081c04382e10625021e043814d018e384432785f901563884053820f004d02ae04383f10f1e02ac01340c7804e0064055c6bd0011006600c879c810f009c00486bd0dcd0176142802780123bd401340298b960d5200cc009090200b2004c25d00ba0534133800901a60a22004c009015600b2004c00904ba0172004c25d0012031c36e8087041600a410280190266048c6288c390566344a063c14d04ba099c3078288810f0974004820b041200b461086e1010e1cf2004c009095e031a069c009005a07e4102820904ca397c79740c781c6037c02ec02d0012081410485130c4e0992013c14d04ce0a22011c08915f500860448b0a8013082c104802d1842002401080230eee03bc392402380420a0c004820b041200b4610802700460fd406340278042009c004820b041200b461087790e4e0c6c0c2402380420a0c004820b041200b4610814d040a008c13280a700ba3904063c6e10dae021e18d860f0db901760108283040a08241328f2f005a116c0438e988047172c0a6852103c2008419d8009005a140c28b8ca904de1c740c18022804300840048717041608240168c210f12009c3c5814d040a017413280a70efe030439e846b1c81017628b877e804300241058209005a3084102802104ca145c38e83170ee100861058209005a30840048021062e0c842b187528043082c104802d184200243a080270042017438a872701a60bf40a6820b040e1c3c10f8cdc804f0084004805d041608240168c21029a08141428513050e099439e80a7004e1d0406387150e1e0bf410f82ed052e192c323863d1b7e0b6c2da86a6818f07a40a680cf062e1cb40968296804f0a1c1028209005a144c1328f2f050a14e4010800900ba082c610858d029a009c10387890e2e1db439782fd0636087c6708c810a161a6434f85dd0c3a2ac466c80c7077e336c66f846115d90086004820b041200b461082050042035414285130e2e1db4132831b0eaa082c01482051e320b3a06ac02101aa039206fc14d04ce096a06ac009041608240168c211e0603b43af40d387ea1c74060873c8157145c38e40a98a2e1dc2010c0211e061c4a010c209005a00241058c21062e062a004c20b041200b461082051e060084004875f0e2602a43b085cf0156144c13280a719ce116c23085a70afa1d92055c02d01be1d8a054c02d0e2607840a68283050a1b7c3b483f50b96378425382d308b61d943b1857d1d31002601081e100ba082c104802d184205340048715015202ac3b68283050a1b843bc86230e5902ae1058209005a30840a680ab043e1cb2055c20b041200b4610814d1bfa057c3278771035e033c06a80d30c160522054c20b041200b46108715004201740a68205040e16ac290852704d61de43b982850a260a1c3b682650152029c797864f0c161ab471f8cf107361dd2004c02103c2123c02e802d0b1a0534198820b040a07ec10382410156335c64282ff05260a3410885210a4a09b40dd8dfd0c9e06e409c870b0a2633e4269850d1b361a7c0048eb0837706ec1038205190a00b42c681fb050a144c36782d719f1084610582070156335c146805d06020bfc0a68241004207842478331044a09a41398631052206e41088139050a1bea148c6310c5e06e416c85b884d300b40a680cf04d2145c137c77f05061b9a134c207029a) (ReplayFast.packedGroup 6 0x1b020b3c047041d053e0238204827f011c2944109808e042208bc0470b8503ee02381d681af2144215884e810b3ba421c8cec808f035c15c849d010a053c7678dc7008e0b3454c4047810a053c6e3804701f60b2454440fb808e06640428dc7058e2c4a023c199054203ec023803b02ce04fc1bd8dd70caa18d4042811703aa07440e181cb04460b446c8835315dd066607d840b0541059e06b808502ce066456b82cd1b8d066606b82610571059e06b814f02ce29fa06bc0fb09aa011c01d811709ae12740428ecf027e03ec1bd838716cd011e0a780fb008e297453a8a78808f053c09f80fb010a12741478ecf008e2a6c54c837b07a2035c3fc86550bba2ab412b8a8481af053c16f404781ae011c0cc808500823c6400f8ed28573053c07d82bf08162b3a150c14f15663734550414f81f6104c07d835d1dd62acc5c5413f96fe053c09f841d15662de209fc0fb06ba102c7758ab315422d0409f8b2a82670a1c09942739c1e00e475c4129897e13a207dc0fb02522a5c07d8b5915662d4c24e80851d9e2d2420e8b3b163a04fe0e1834b0b7a126c0e5813f0572213c1658563061e21f418c8846827f125c24d843907322772094c0fb1dd62d6207dc363010b035c02380850252291c07d8135146504a60428a571566102c52840fb810a04fc08b80d7008e121c1de8a5b149e04f41d88a4a810b021409f811701ae011c13980fb026a121c1de83b1172a2dcc53c813d16fd03ee07d813f046e045c5788b59010b0214150813f01f605540e180d7008e2acc11b8117092e072c24c82b90ac61224578819f16a6103454b4085854204fc07d8155046e00cc08b8af10252185410a808515c504a615c80d7008e126424b8563091204a46ca413f81f604fc06b8047092e126451c8acf02aa0b6453f82bf0572158c24481290816365456042d9827e2b3c559840d15950a3e06b8047093212741b54273851e09cc5b342bf95962a7c53f42bd93f20ac6215843910b10a861c2838d029f0a3c5b140fb83aa07440e181cb147e03ec5968385051e2c8207dc1c303a2053c0ea849b03962cb407d8ab310b22cac1478dac829f07540e881c303962a3c5968a9f165604fc55c814f08162c720a7c11701ae011c7158ed5026a2c9459a8a69027a2ca209fc1d503a2070c0e58ab3029e2cac09f82cd05422a3a09fc14f03aa07440e181cb165a0ae46e6813e829f0af41588ab317160afc6e6814e857f045c24d849910660fe441842bd85622acc1668aa717160af4166814f154e295c5a281c301ae011c0ea81cb026a067c53c80f916fe05f417f42bd88262d62158c0d7008e125c0e181cb09320ac40aa8dcd0572158c24482dd09090ae608b8497093620d42158830856337345598a51081a28d2109c7d50f861f8a0f8c2330425059e1308aaa822f045c24c849b02ce2c145398b2b03e22a3c0e581d503a2070c150c40d165907c608b8167160a155c10582af0b7a07440e5866115ce0b94188856509be094400d4167822e07c415c82b702ce2a3a0f8cb19022f045c6e681f1056a0ac454941f1855e045c10d80170b7a072c12a83111c8a373458382bf1511045e0f88117054107c62de81d103960c0478182e305ca155c57384df1ce6078208bcab3022e074424d849d05b20c0c0f88305057a0c045a082e5083a0de459e430595660b6408b830303e20b0424d849d060a0de4550841d15310c0e24e823504622b2c51c841d1d9e2b0a16cc11705e60bdc24d81c30696213a0f8cacb083a263a08bc1f1022e0b620f8c1d106060b9426f8f0305c6155c0f085bd039607c453f8e7315cd07c624d849d03a20c0c172837905c6155c15782bd0aca2acc157849b05b22d1459e8b41083a07c4048430386062acc24d849d06020c141bc8d9106262a9c5508a99146a10740aa881c86270c0c18083051b222acc24d82c1159e2b2c4c780fb083a2072182ca8305822aba181c2d903a2087417283018cc23b9c55a82b115790bfe07387b485bf097c53f42d985b20b7c54782bd15250b7e16082c316310b6655c8a7f057e2af216bc2d705ee0bcc42542d790320bd4492414f83aa07440e181cb029d0a8656782c1154d09ce1398a5707062dfa139c3850702293a0dcc0e707a9067615088d6829f2cb452b814f154d059e6e68ab8827f03ec5478155146903ee0a88153147d035e07d845b0b7a169c06b851701f703ec24b84990d4a04fc22e846311e504fe24c84970d4a23bc23488ec81f7035c22d81c3039603ea06bc45b0b7a035c17f85a7027e128416b8ab3033a0c0209fc5bd08b60bfc2d382d71566067418240d788b616f424b81c30396035c4dc813f05b219a40d0413f8b7a072c6fa82590b4d035e24b83031306035c0b387e681af125c24c8a0f0aee1274503849b141a0744143827f0506284c4b289d11286147c06b83150b9a0bcc09f8ad5133e191c6df864104e63a0c6d34167892e127450380d102ce259413e82811286274450985cd07da16544344167892e127450380d10932283c0b3832d0606260c24d8a0d091a0b7c14289d112860c540f482f30682193c0dc813b10d10b7e17d8ab3092e0c0c4c18499141e127450381d114260fb45bc844116da19bc1d383a9043a131401282ab05be2c32181c56305fd0b7e16f89b0833b070c0e58ebb1c1a067217fc4970932)) (q (ReplayFast.packedGroup 6 0xdd46a043cb84d212221bacbe71856351469d8d3701ce1faa110cbe31a9234f469a83751a8e088463d8c2701ce0efe2678d228443351c69e8d49079634e412b83d11a46342c2c8822115590dd61df83b1184e0dd469c454383c20464211450b9a5e3d04653413f850a031409f845309b334747a08c9a827f002409f4407977e0fe428584d1080d0dae2688130853b0a741b58853062e2122250c00515ee2ccc2508a3c88432f8c5ef8bdd17b610845f043d597be054462e4373826a12aa1a1c3d509b20d0a148cea306e5082610482f7052208a229fc46709ce08a229dc4dd0d7d14ce65384e31a5d14c60ea81e08a5f0c446b643739e120dcc172452d8a6a038413d4529871234f21f5c54700120fac0ff437581ce0dd2293c0131ed9149635f883a87db0b9415642f789f613fc08b42e785ee0b9a179c2f307da20ac176882887db0be4178896c86230fb4188406580ca388a291cd811de210a228ac5530b421592265c38b06fa2f6a114c14f040a15920a3c1030452277c0a38428889b206421c893886231d145de411382260c421d5c6a508d20eaa137cba504de105c265426f974a177c1374359896611342718358857f0f341e4844f057d144e4dd89d3062e2382286c28709d90a4e21c829289f3148428f889c8247048c0908806861b0c34506842f10d10b560e282d488e708c47a042e7902a0b9c40b42f785ee11ca1d7c4f9075d141e21789e6875f20bc17c897c82233ca42ab811302220ebc15342f385ee0bcc174883889f30bdc179884c89833c8c102433189f20cc21f1ce3310ae21d41f18880861f13bc187448d94121302245c1ef19e90b5e24582d7091a25ea279c30d13d1055e301815689e31efc43583f510d113b6215851889b7355c619817d18f1136617c82ed1081135e61a817d18f911ee23d81a286870d0c1ea44cf8b22060c7ac442b897a13a21b7c36f01ae0be442e842b10b10fee1fd8da311010fee21783fa899b11ac23488d68987130c56c44c998ee30c40be8d548987024c72d44c1933627a219fc3c9067e0f3216cc8d511a60b6447844b9864a26a225bc2e508c3118448b44b58382066a259cd6909c63312120c24107bd12c601d8ede86cb353461683651a1912a62628518811734440458c30840308046c68aec85ab06f40cd4131871204c2117c32705a900c61bd803080c7018c11743138a8a0c4a253c4d31319128627785c0893b147c2df449b8932315c2068d2c8933102c20c8c5e892f0fc4329446193221182158c4370561123617c882c89170b5c483425d9e060972243c3851a4d121608c842688870be414e844288fb00141be8b1e82bf34bc69a8c271a9234f40af8d3888db12dc7278d9888cf139c1484461909a0bb441e445f870234ac1be8d3285bf0b7c10d4457911a24f4192892488a7115c22943d587aa214a221c2f9088621221a1c3431045115e47a8325062e248a229c8951112222a151c2a306151126405843511d50eee351897480eb01d41dd4447862e26da222c1e71099027e04f825288870c5c1b544418b8e17cc25340bf8c2202fc53144259e760b9220ec41d046e08d4642441d976a08c45e24411975231141198c38881f35546a8837d1a9910164b98405046a08c451b44078d3a196c34887f9176510164b98a3d04662ada1fccc9d17b10fde0218f4a87030e1c1c08d2687db08dc1188bca87d709a40e843db845a0074182400d801a240a1ebc2ad059d0f5649782f113250f4e40f892b05de24620ccc827043e20fa0a5c19902950ede235846911290e66498839912c10ebe19a80fa87571174477437986f232dc65e838517750ea61c483a4874f2f2c1c08bc6874b13541198656806313c404c83d100623b6a1ccc21f13290e3e4e1893086f332e41c683811771072e19b81e103963c7a138c927128624fc13888f886eb0f441ca866707ed0dbe49c8819086624d21b5c29d101d0d76430884b100a131c42d4357839a0f721aac4f50b150d0626e8428827f0cd408b813f06810d4e0e7842884db09b41a98bfd070e301a1a9c38b071a358a1a6c34d17b20e1c5ef434d87160e346954347903224e477d888c86870bbc48e41a5834a108a1a0c58303c1035e06b84391d790cfe2248e5a866313f408b432b86560cc45f5837b17d10cc61c183891a9508be0f5837283f32f5c79f8d2282d708bc0b581f901f50cb62ab8e028297052c07d432b9aa22fbc1bf8d4c85bf005c16f43139e4608fa187c53315c1050672282a702820b92182c269057d0c0e1f783e313450c060f5842485ff00e425b42df83960aa216ec3e507c628b216cc3e511c90b4622982be859b151c70442bf89fa0eba15dcd3f1a4216446a042b99e8e0d2211cc2ed043e08e2150c26908ad09ce19a8587022d05ce04b8272814b05cc1d080a4852f0a5c16082b318a50a5e62e82bb1a2908e611c8d791c2106e60dc82970f9624e47bc84b2852f0fbc1f287cf1ef2251a0dcc93b12a61f441f18f791291056e21c812105ea173c190815a80d30a7c14b406580d2019407d4131806a06e2012c02502610a3e021812a81a3034428f8d82808f011c2bc41ff808e07fa111c047097108460238e62841f011c7324119808e0462102c0471cd1075e0238f608257011c09541d5808e1fb20e8c0471bcd072e0238ea68387011c1084199808e) (q (ReplayFast.packedGroup 6 0xb7e120848c852f0a5c3a142d187ca26820d2c63f03490aae77e880282eb0edc0ba895483971a940e542a9853a10e445c426b95d209aa02ec16f00b90a9e05e848a8143028416841418aae05020b5c20702d50a9615282de83970eac0e541838a36147425d41818366060c0c08c0c82270aa408982a685430a8426d41b398aa34940bf8c2282ab328c2718d2a82a7054c0aa8baa82af17341a485950c9606cc0ab4137855604dc467843310090a86150868c85c7005c156426b801217fc13542a18302060c60841f383e611fc6f94197832e149a035c21d12e601aa0fcc1c7037e066a0cec19d03f212e417d831f033906a628f8521118613e4192896882930f0418a8323109101d615081a9029201d216bca0314020fa44fa42ab889210f42188808854305241dd81a885231f2c49d83f512710a2e1f883ef0fa101be18581c500dd09b627c8db684d325f4460831b1355096e3f48d7b13d508b613783588443148428f88fa842714ec2744197832e064c07d4025802a0092104c0d901f107fe2be854a83f3111c4e641d7853a114c03e80770425062e0c5828883a709ec14441d1868213a20e5c8f308c623b20e0c6ab0a79062e2968d810a99018e031850882eb11bc448406f82ea0c2c0e3806e82cf0bc445741278aae0b8200fc549003d04660938be3023234ba0a3c919121a0bac40f413f827e0be4178898a827f210c176883682330dfc69a40639afe0d7a028cd2b15e2328a023c28113bd00d617082e6803f007c0318d9500a20dcc27385470a1e07041048264803f00d410e8973003e139c031800905020a142a389df0456143c25586c30d7e3c7c0eb81cb03b2116c16b804704e60a2c164858509fe0994053829106ba0be445f89a9139a047c3214035803e018c142850f037a0b9441d86bf0442118200fc4e7003e36540098035050208b201ac01f00c6143c0e081bf0956151c1b98287069e3ab46ca83611736005c1d88471044207fc1ee81d304da0dd427380090a7208241148bcd055e0624652840d186d007e2738063050e002414082850a8e143c25586c3037a06fc0e08035028e277c116822b0d7e0f7c00f81d705c6072c02382730b0a13fc1ed855b03162b9c155842105923d7413280a7027e0d7403b821303f100d6031850f037a0a0414382e5006a059c1b7403580c6143c25581c10d86151c1428009072e11c401a834d03a60464102811704b613f41e480a704be0a441fc81d109310886255847103a6143c0e0854709ce002411084670451074e28781c1037e06f42a380091e42074c134833107ba3d42148c937111a2494263893c84d30d0424281e08313134c6cf8cbe823304641ff4167869a0622093c4cb090e2f62035c12702cd018e1428281050e018c273836104d2062414882a10d7e277c1bb806b096d0a861438063050a0d84134838f03110a46081846084d30a04142806306c2139c2a3800904d2277c1b882a1066e072c14882e506620d5a1b8c28100c60d8413489df06e10dbe7ae836e86e30d341408287061a3d74081836f87322f0a136cbe31a9234f469a8ce9184e329c1c180e7139506266978be31a7a0e247ae40638a8e0a1414080631d5a139c0c4803504da1afc41d82d705963c7a136c04f09ce3ab4004853913be09cc6e68ae7040a08a429782e104b60abc41d84eb04da3a445db4035809e151c00485391a5e2f8c6a48d3d09a200d41c48dd70cb21a6c28484eb0a7d0626140828500c63ab42a3800904d2277c0c4827315ce0b84150c83b086e10ec1e9891f10a109a635f82bd0852073c0e9c4e70a8e002415085428313018c6e6828100c63ab44ef81d1089a3d140c441d18a722f241fc8387080e163420284e70a8e00240e882050aca09a41578e0109c6102c65241378892234a031c547050a0a04004806309ce3654009801703a604dc1d180631b2a004c00b81d3026e0a04711834f1dca0dbc1508085009e0bdc13242a18852073c150436f850a10142978bc905420dbc1bc838d04620e9a150c4c509ce00242148f0f078a0cc40e282a083a7151c00483cb0c6e0dc41ee825b03a6081209bc3d70a8e018c1408d950026388c1f584e7001214e409b80850852073c114437189ce151c1b886371cce0e721ebc0631b2a005c00980090a72119c1eb804f073a04da1ebc00908ce13142a38063050236540098e2307d6005c1a78085020609cc1eb43eb869e3b942738287001210142978bc9177e1b6c1f58bb30452134c0048539055e119c2758d9f1c1d0fae1c680e71e021f7a1e2c4231e1e112c0e8439d89ce151c1b882210c6e0fac1ee81cd084d08861bb8f7500ce0e741ee41379cde0882031c547050a0a0400484e7078a018c09b83a388ce072c173413789fa0dc40eb852480c70a142a383c509ce002403183a30d7e0dc4233825b045204dc042804e86e30e741cf83708747113449c89251a5e318420d867086e30dc47a88f1680c714e42a383c509ce002403183a304aa086c00983cb0d7e128411443cb89ce00241bb8637073a04dc12d43a389ce151c00484050451018e29c8547078a0024233850109fa0e741cf83a30796086403186bf09420cc2031cf7500c63d4421343cb880a045a1e2c4e70a8e00241e483c5014e031412f8903029e0f2c0e842e785e60b9c482418997be34ac0c48ca286eb) (ReplayFast.packedGroup 6 0x136163804c8227116c2ed895082230adc271403980722b82085ccc3081a3102084c3f31195040e03e81e50b9a3d1c01340f581ea144c2b18269020622dc18a88a482070c5c190897681ef15ec72540f581ea3cb446040f5864a06c2079c4bf097a397c25684710b1503c607383a881af1524540407f86a200f40fe809705fe17a42f585ef0ba2178430d807e818b0e2c10a40b18bde3672052c4df0a9213a2051c3b306c1027e1af8659012a18942f6869b181602bc18f898c812703c439540758a2e0d82012c05f00ea009405e80c31da2031400484810ac6157c10d8093044a0dba049c0090ac6045c0a7857f09be137412d808f02821afc5e48cad120d023612b81d280b7003407c402580be009402d8e091da20dc202dc0250a22017c28b81ef001216942cf81fb034207240ea4025811a016c00482651dea024c071827f0ac6157c57a80250c3e027c19a82510afe14c204fcae704a600d417b8b03156e2c5c15b81728127017c02d8ed11b7209940468075001212041448e55049a09d413b814f097e137470085630282022c1708423079a096c6b78cad01260bac042408d811a068c1ae805f069a016c046826501463a7415382f7013d028e02d8265011a068c02f80091dea0a24126827701150286006808e80b7158c6e6821b0026005c046847b07ce016a046c1c90969016e77a855f0346168416a80750012045c0ea82250036388c27d82e50226016a03ac07506c23ab41ae408b8b4208142984075818a030c2ea405f850e023c00f405b806a06d2022c0790f99010e0b18daa804f0be41a4400d801a0a1c540400d81ee03cc143800d004e143c00480430c7e04a418682df1a79010e00680f70a1e010c1868043008a022c157800d001203dc28780f3050e0d4c2148143034a071402f8241016212340e18296808736440218027001a0d8c07a80e31a9233a469e8c271a5e34d40af84d100760dec1da86550cba174c2f8805b15c20f3c03a4045801a002407b850f0086009c1b180f301ea0a1c0718dc704aa02340228d491a7a309c6978d0b09a228242584045808a003400480f70a1e009c1b1845f01623c5427940939a7a117c0aa408b9b22003400480f70a1e010c013836301e603d404581f5011a0a1c13f8265047a042c138815f08be055404980a106b6320c10f899c8143138c6128d31027a34a2049c96712ca0fa44b1408d85a60f7a045c0f70a1e00340388983121225bc141897d047209fc4ad40758216342a021c25904c2009c1b180f50086038c69e8c271a5e34d46858ca7007613541bd8ede8087010c07b850f001a0024288859f00360c341a981d4808700342864027801a0a1c01384ed050600342b1801c804f09fc021804f1c4a00340138e25001a03d41418461003a0b841648264808703dc287800d0506010a02fc55508460c32021c46102060c32013c2f70162094c0fa8026805b155c0f0402788c2157400ec3af124e206c17a8908801b03dc287836301ea010c1e4800d005a009c00e8f4d04461222021c00d05de0a1c270403189de091a006c01d06c603d4177800d00620f241cf828704fe14dc08b4031801209fc1898116801b00b423b847108b6009c00682ef06c603d4143856d089e112c2c483c90846140c130828304fe096471280310086271402f84531172110c338405f98da353c2098d58808726fc06b82a91c763bfa018c9bf050e038c01880d707f60aa40b4840f06c900c66b08d3d1862340465e84c909aa08c40d3402d804e007400682ef06c603d407183c7079a373c130802d07420a0c018800904fe09641898e25022e0c142288299055e010c1378d3d1a0232f4118808a80870a1c07181b9045a27141f182d905f20e041ac403186c603d428b83cc805b0bbc1b180f50162080a013c00d003a0bbc07a8027050e0d7413f831a804f003400e82ef01ea03dc67a828704fe00b47128e0705aa00c41b180f504c201d40134031859e13041f6401d801a0d8c07b80f301ea07240278e950062066c00e403186660d8c00283371b8e0b9c55b8a8b08fa138c0888ec6803b013c00283350666158c154841915210036177836301ee03d4018801d06a60fdc74a804f000a073c0e4833706660abc14380e302f600b40bb84790802035c0428dcd001a02b42f7861b15622adc5628293123d007607b80f501e6042402182ef06c60a1c00e80930296017c0468e090142065c1e340a18142045a049c27f1c4a010c316401d801203d402182ef06c603cc0498f15003a029475784228127096419f83c901460c0203ac287085500c6177836301ee03cc07a8009004a01d419c803080eb042414781c302de064c1014031804a3894021821b05de0d8c07b80f301ea07d412e807505ce3ce412c820f12e600145938af7163e00c4591407584ba0444261826509ee024c17382ed044e01d458b812a85df03cc1ef82871c1105a6709816883db07b47a489d083db07b4222417394ce2adc5998adb02e62c8a168c28707c6271417782d10606265a168c28707c60bbc4d382d11331022e0458cbc86e3167c08b436f9dea0a221aec48303450d661ac8c1309ad0d666368c2f02fe356a1abc8df07de23721a6cf4d044613b218dc4c10ac9027e13f809e836b126c0da42fb8aca168408b42ed88ee376a175c96f05da25f204fc09f04c9)))) (q (q (ReplayFast.packedGroup 6 0xee0318c4b0076095c606406380f630dc01f803b181a098c63284ef0112018a03dc03b04be303201dc03b01422e9c1c48083189601ec049c09509aa04c2041c0a1174e039c1c48083186e0e943fc8c430cba315426f85f102220bfc627832d18b5020e0508ba70712020a044c38718c101ee03d8c36810700ec03dc26104be09546328c55181a312c03bc4d1013d01ce12f8255181a3754625406d89a6008a033c4dd032e020c6f24059834a000a02ac4e500da05aa005c0e709a638d46d0861b001602c201ec13b083d009e033805911be009c0848054804f009c24f8807024600f4033805911be172c785827d1bc2226a033c059004e127c03383571195019e460803d100e009c33282f9111d016614288cb007a230414387c7004e0a04447889b00f6125a01ec8cb004e10f4403402791ba009c465880708760a1c3e38079095e2304447808f05f22f8a013c8dd100e12bc4478e9511961f1c03b88df11821734013864d0d2e191c320864b0c420be40f2871b0e3e04b41f9810301a208ec44d85950a8214f40ab8093043a236429680cb019a134c01e80af0bd209240c185d1116e03d4095405585061f1a026c939124a11346234049884615547874041857a12ca015c52b051900860cb84e88037099c0a682248003000431c4011899a280423788d28007066c0f040018152000420c80ef0002004409a841701d1000604481650006022400880490002006c0ca8f2a80030044004810f0092000404d802b00ce02aa00dc0110092006c0c88f2a803700442aa84030012012407d839303d5000e20580c68003000c0208021002203bc05480d506fa000406983b9003501060108011078603bc054801b882a03a2001c0030036155406a8549006300c401b8009047d00c60928e77006100de2cf8116806308fc08581e08037006c06340038006008407780a906fa00040698011001a09ac04e800900820d9c3618f151eed000e001802101de03b42688adf00b1008e01981f0800700840018b57070a2912001c37f06fa2952000c495092613441c880030bba0da432a800080433b94008401b80223b9408d80ee8023037c04b808901ca01cc06a8105002200841058557009a0b2c01b81a50035004608280df00e6035400880d3006e0e44336862b04aa015401880228023025c04480e500222aec08d80c6820b004403980d509a2039404b808901be00ec6eb86730caa034c33a817f004204140b3417f81be004403980d509a219cc0698097011203941058557034a0b2c00dc5650a2a065c00d41679576031a039c07302ce031a039c09701ca002404485551d5e112c03941678022046e20580a881cb03a400884150151025e008841901510046077801106c23ab41d880970111004607780111d5a022406a8ea9012f03a420b80a8802303bc00880df069e00de069803701c901ce11f8116806f12541ca85dd0d3219b430e85f10b6e06ac0db85ad09a63d3c17f8d831b3100460b280df01de02240b3801101d205fc1b084950922123c46688d31dee2342008c089006e12541b083b1077a034c06a8351012e3da433685f10c3a0d3c1b180e501da07f47078f4f1d8604bc08d80730021059e0d18cbb06c1059675680ee820b154408283fc821713d408b4059892a124c02c837f06d1019600681ef017a0024032828304120bca032c10b04fe02f40f78a6300c9042e05e842481ef0a740b28166802b005407b408b8216102420b8c3c800b001404541b1800a0bea0d3c00504510696002833082d700140b541a1800a08420cdc0050409065e00281d4822f001408b40fb800a03ea0b8c2bd087610b443c416f83c638da062c291018a1f3c1f9895282a7054c4d9413f86860c7c09f8452826704cc246412383ce076c46e40d782f6047c091882e81070e6c1f04039856e085a007c0d718ce3b9406b8c67181e003c1b18ba8801f05bc01c8c6f1872003c0418f4e801f186c2f7803918de31ac0b78c391b3a002c2698171001e31b20b8c16f010630e20b7c16f01af035c0508ba881af065c06b8c39007231bc268819b181e1a4432e85f118d637540b8419b81ae097c61c40d781ae065e1c48c6a81af3d04041c23718a900e6635803918ce15241308c5518722a04634806106f611cc622403998d615241b18ba900c2311402b826108223aec60780d7187200cc07380830bc617b401c82591899035e1b180d6832701d408040d79752035c634838318d505f61a782ce800b00140be418187620d82002cee5000905560aa87c505550016002817d80be36f419c8333001a0a22002c0a7000a097c481406594c201920bbcf5d00f601f43df4099850e2082018c2fd013200c20b9c28904aa09ea0b4c2430ff901be0b4806e8103039c01785e70be202040058d9c82e30954626416f869e319a013c1e5004d010e232804282bf11a40af416982e20a8a031c4d100c5059619d844282bf079c21c84a482ab076c0ee81df0f75053e0c081b3185205f4631414b85ae0b7451083ef143d050e42e87bd07ea217a062c28b0521013e74a82bc801f039c1c68da0800b097c0a1800d01c6013c4b980a7080a02f40608e0d000a256401f800f0c3617940a580c51479052e26a838b0d6503164b98335066e0ccc17380c50ac6114c520414386720ccc050801f051104ae2ba829502c9) (ReplayFast.packedGroup 6 0x5bc067827d11fd006641087d100f224ea007c03b0fa6241a003cd5f064a39640434003800621a402c80071d1e01c4426886d004e0c9402f886b1bee0fbc42a4007800621a402f8007001e0ca2003c05910da01c4426801d000e0c644228249104a006400181ed10d2017c43586b11e66378c01487be801f000c02f800f09e1007600c8071109a000c434805f10d6386c6fb87bf0652003e0f780dd017a016a003c00310d201644368469003a07bc0078007000601c4426886900be21ac24e803310c500a6032881a803b003c001807103da2134434805910da017c43587bf09e2006470d8ca90d620c8c290882f104a01fc230401980b221b4001846910d1003e001886900be21ac02c886d001e218c19e851f08d2000c03881ed10d2017c3fa886a801f003c06e81ef0a06001c038884d000621a440d826500ca0834708864b0c42006407c400f80b221b402f8071109a000c43484f1001e0c8c18c8591105e2114358816d06160a7c230400f8006017c3df805910da21ac038884d003a21a2003c071109a000c434805f10d6016443685c50dfe1c0405380290a0a02f43df84f1008a01546fe8e2d1c361f843278647104a0b6c2c780c9035e033406585f90c8214b43ee80eb00d62114003800f060e3a6c01c824480ab029c014805910da017c05e8045016e01c44268323063220bc422816d14ca39d418583ad053e062a022c7bf00e2000c434805910da017c435886300e6395c2c885b28053000c038884d10d20164436805f10d600a44318469093900a6053800310d2017c4358045104a00a405e87be808b038429a852d008a07bc05c80b300aa3de2035c0c300d606540d040458006017c2788045000601c40f6886900b221b443382db0ae21102022c00300be13c43df8071109a0164436886b0fba21140e08184803b11a470d400390aa3a54257884d00be21ac02c886d0b8a1efc0f480771036023c0228289003a1184068886301c214d403f808100062ed2040c06102e501fe02c886d06320c94422802700f705b414f86ae80ef12bc3df805f10d6213439586470c8219fc43181e907e6016443685c5103601141448e9f0572038429a8685035e087413d85b1047a092478d884480b301c42b1801d004a009c048805880e312bc4348ef5004e017c43581f50f7e392413e882480b3035c011405782663de412d404b80161064011404787ea06e201fc009048100ce0068ce480630b0c5eb402d801e344c16082b5192d004e4d9815307a9000e106841d014a083420e8061041a151c11b8bf5083a004c5f4803f09be002400184eb00620abc03d401386c2004c7728b9f005a0ef41d8803317e900b626f8ead00c2068c5cc8bf10956011c016813680672fb409e8bee8063197c0c44013855e0b04159800f17aa01ec086801308b100be17282e680570af4005c00b01422f8a00fc0310abe12a2005c00b1dca002c04b8d2f1a7a0e24005825f00e2142c297806104ae00ac5e68d2f1a46329c019800b0a661adc15782b70586164468b80231146351a005c00b0a92012c6538c2700e20184674852f1a7a015c07881931a5d002e038800b1a92012c6538c27005e01c469780590a5e007c6eb85330cba0abc2f88d3d0126020430c8d0b02f6047430f86b9004501660258071003e142a02bcc270096329c69e80f11a5e039c02b8d3900fe3ab4011404b8156309c017807104aa007c0058d0b1a4601dc697403981fa39e2005cd3d0136329c00582631a92134c12b8d0b1a46012c5f18033026a351c2c884a70d3e187465f82b70586345c08680228017016461380950072002c6a440399502028c75480390956041a005cbe3194e007c054800a81372f8c6f4825f04c2095404d8c2680b301647728c2680b334f42a48d4900b234e45f1802f0a72039c23684d3013a329a02ccd3d0a9235241438539003e2f8c07387d707620efc6a3402b801214bc2a384df00b1007e5f1801f001202b4613802f1a7a0e0c0738d35150214e401585491a920a0404e89df194e14bc269818f08da342c69c827315b1007e5f18d2f003e027a056cbe31dca14a46974095812a34f2055c2611a91027e1bf8a811a6902565f18c27013e34bc1c48095050e142c054c0610a5d027e5f18c27013a0a1c0718061150238242978e950371025612a82611a16352404a836a813b37a412a82610137342c6918d491bde0bf41648d16812f098c6a44089827e03dc229408385ca051407f80b51e750146783805080f7137c10381a680e7213443587bf0536218a022cf5d02ee011440d406d9152024400740639bca065a000c5c5000100ee3dc87c880733dcc1ec402d8c7e148a011cc5d0046315c0168ee5181900b60168ba700460d8c62b402d807631940398c3700c6316c0118c5701ce029c0048c5504ca1404016861b0bde02b40c0814e805b134c03680391886313c26f802c80e700ec632802318ae039c017807280c700ec632802318ae039c0178063186e01ce12a8de91896315418782fd0592313a031c0e7005e134c236812f0a720f445408c588077008c62b80e704c2152461b803b00c201d4621810100ae08cc62d8f651b920bfa01dc38d18c1008e0118c6501422e9c12c826304c2312c6068093186d008e01d853909a202845d383890d2219742f8861d00e630dc01180611885)) (q (ReplayFast.packedGroup 6 0x4c11584e900420d042b68009000e051c48c88fd129a03142b1832f0a4215ac00089548013028417889991162269403e8435002e14ba002c00f00060a0c257834b03b206fc00680a1059a04a427484dd037a0d04004800b002608ac002852f1b9a00443ec81528023137401f40098012001c02380851ae20904110400d80060a0c047800f00060a0c008801304563bd4005800d002a005c1888018802f373412f8ba08023002c00780031dea0a0c009822b0022005400b8019800e204412187b6802f14bc11a8dcd04be2eb200ac7b502d22032008c2b100060d2c0de81d08017002c001800d869606f4257800589d20d0415881708007003c144800d002608ac00180051d2a0b342748021025213747bc8015006600dc1aa8261044e004401d801880230cac41d80111a1200a200ac00f00260a24001800509d204a401080c1002e00546ca82e3003500566ca834f0029006e756817d0531005e007828900060014274802101820f241e6844f0b42018a002c01308c20084009800f0512002400182cd09d210ac002857d09ba007400680310016005c00d844b0846013a00dc00b1b9e015c15d8efe800b13740068063000a158c6e7804906c20b9c08c802a800713a4010857f00060a6200bc00b070a0e346994003804213a426e82cd1b4a003c144800d0026012400b825904aa095c1278309059e3ab40018f79057d000e00184610231000e41d800b0a0e000a00bc4e9001e0a24006801700de0c2c05d8a62802f13a426e82cd1b4a012415780210afe003c144800d0026198402582a7002e09940198e950912072c1098040802f13a426e82cd001a3a5477280c10912015c1098039068d004e781800f0142018417281bd0026005a00cc29d033a11540d4803d1171005e03084e905c200840a0857f0531004e1a580830511003e0078019022e15b4050806109d209fc17082e51e1209f40de81cd02e609ec046824b049209740a08ae70ac6014c16a836102aa019c07987d90072004c042882308a605d400b4019803609e4093401781b6207a007c0a104fa13a413f802100c20b34017800f0492162413d81c7037e073435783410cc229cc00b81b506c23b940cf8265077a011200bc6af0cc2007c124883b04260d84772819f04ca0ef400c810700720a840a987fa801f028413e8129001e19841568115002e36540da82131075003e050827d09d2137413f842b00420184166802f04ce053401a80310016010c01280050ac615f4024800f012207fc01680230586022a021c00b014200c413e84e909ba09fc030806300860b3c011800f02a2052401640439d5a0464021847503ae342426c40439d121f645e48cad00a100d641d8035059e3ab4109402f84ce373412f825504fe09f40478e0900c213a4010842b02e613740e381bf039a07e4214804b0616010c41d802f0432158c6ca80890655010e0a68031008a0014021844f00c5012e16482a4808b002c256814f026d010e03181d7087e347c1008d068063010c7568023001600c420b8be48063010c09a803080872f640218be5082a002a021cbd900863734025404397b22f7c0218bb309c60abc166819b0361010e1c3800a80632f7c5ce8ea91d5a2f9c1b0834f00460ec45d98bdd006204f201ec1e7087a35c201dc9c505b20c940a54027906a0bc44b8401f849214b200ec549003d006675484aa800f208400e8007121e009c01e892d00760064449403b85ea04841a2864b0c760b1432486950c9e182c2e4846f0376063401d822e80330064410801d000e243c01e892d068a192434a80271b5e11d4089403d895e0062013c019003a001c4878327063a224c49081f31289006600e8007121e20844a9815f0d2619441a2892d00320c9c01e401990420074003890f02be1a4c3288345125a3bd40364007803a00644a98043000e224c4108ef51d1624b200cc043000e224c0228027014200645f9847f1289011600e8463128a16744a84043800e224c00e8027008624b418c8921008a01ec14440459042011421d893a808b208448d8043003a24b42e480270fa2057449d4043800e00f677a8892800f007401387d11042078c08f8007064a0c7c4968921095e01a44a98cb31236057c09c868b0c0600640ac40079042009c3e88007095e254c0d6893a800f208400e8027125a00f4490800702c625443ee8288807b0074410803d1259007600e892d12ae009444988210086243c190806c8087158c4ab401d92ae009444984af12a611ac65980270fa220840f1893b018a128c6c5801c807715bc1b64027804e0a0c4964027804e010c4a94027867602642e7843900760bd4771890f008a224c48a8baf12421a2c3438d750cf219ec013894e808b026401d82f5121e00240f780bd01b2016a01dc04508d211ac22e803a808b061c04c4027813204ec2e7833b02b624540138e0b121e24844a881791dc5010e0fb8099095a251470b8e5f08e2224c4ab895102c6001a01ec161000d00ee4ab889300ba2542019c03306c100e60308bc88067098c019836304fe0a0c1de8dcf077a02fc4df83b31e4e140c1438ead00260a844068805101610dc136403386c609841318283050e038c79d80610856382403a82e5135a3de428c80bf1b9e0b6416881b9138a052c1928d088053115c0264027808616bc217803c803b) (q (ReplayFast.packedGroup 1 0x76400580050002207c41f81990f82220441382e90a42009c35385631b7e220c35085c51b6a3d4c0a14001800a002c001834b037a12bc0078ef50506) (ReplayFast.packedGroup 0 0x2f800f0026000c141834b095e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19837 : (runProg 6 (evenMask 217) (s19837,get4 s19837 0) p19837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h38 h42 h76 h84 h86 h88 h94 h100 h104 h106 h116 h122 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u116 (R u113 Z2569 113) 116) 122)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have u123 := (R u124 (R u122 (R u116 Z3099 116) 122) 124)
  have u128 := (R u124 (R u122 (R u116 Z3108 116) 122) 124)
  have u108 := (R u124 (R u122 (R u116 Z3111 116) 122) 124)
  have u92 := (R u124 (R u122 (R u116 Z3112 116) 122) 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4909 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5785 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2131 u106 106),(R Z6851 u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3433⟩,⟨⟨Z163,(R Z5051 u76 76),Z163,Z163⟩,⟨(R u88 (R u86 Z1212 86) 88),Z6106,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2390,Z7175,Z2390,Z2390⟩,Z3739⟩,⟨⟨(R u1 Z420 1),(R Z5222 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1465,Z6336,Z1465,Z1465⟩,⟨(R u113 Z2745 113),(R (R Z7378 u104 104) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R (R Z4087 u38 38) u76 76)⟩,⟨⟨Z690,Z5541,Z690,Z690⟩,⟨Z1823,(R Z6639 u104 104),Z1823,Z1823⟩,(R u127 Z3162 127),Z4522⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4934 u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z923,Z5836,Z923,Z923⟩,⟨Z2230,(R Z6927 u108 108),Z2230,Z2230⟩,Z3510⟩,⟨⟨(R u65 Z238 65),Z5103,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1264,Z6148,Z1264,Z1264⟩,⟨Z2465,(R Z7230 u92 92),Z2465,Z2465⟩,Z3826⟩,⟨⟨(R u42 Z475 42),(R Z5255 u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1512,(R Z6460 u92 92),Z1512,Z1512⟩,⟨(R u63 Z2815 63),(R (R (R Z7636 u92 92) u94 94) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4158⟩,⟨⟨(R Z721 u94 94),Z5628,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1906,(R Z6726 u108 108),Z1906,Z1906⟩,(R u122 Z3209 122),(R Z4618 u38 38)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4990 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,(R Z5986 u94 94),Z1038,Z1038⟩,⟨Z2300,Z7049,Z2300,Z2300⟩,Z3589⟩,⟨⟨(R u86 Z289 86),(R Z5139 u38 38),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1302,Z6196,Z1302,Z1302⟩,⟨(R u113 Z2532 113),(R Z7278 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3881⟩,⟨⟨(R u79 Z550 79),(R (R Z5279 u38 38) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R Z6512 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7671 u92 92) u104 104),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z4322⟩,⟨⟨(R u79 Z745 79),Z5706,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1969,Z6764,Z1969,Z1969⟩,(R u127 Z3261 127),(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5020 u76 76) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z6038,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2352,(R (R Z7113 u92 92) u108 108),Z2352,Z2352⟩,Z3644⟩,⟨⟨(R u79 Z346 79),(R Z5164 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1389 u92 92) u123 123),Z6254,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u113 Z2632 113),Z7330,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z4002⟩,⟨⟨(R u15 Z621 15),(R (R Z5464 u38 38) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z6575 u104 104),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R u124 (R u122 Z2995 122) 124),(R (R Z7749 u104 104) u108 108),(R u124 (R u122 Z2995 122) 124),(R u124 (R u122 Z2995 122) 124)⟩,Z4426⟩,⟨⟨(R u15 Z762 15),Z5749,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R Z6823 u92 92),Z2029,Z2029⟩,Z3352,(R Z4865 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4915 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5793 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2137 42),(R Z6876 u108 108),(R u42 Z2137 42),(R u42 Z2137 42)⟩,Z3455⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z5061 u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6120,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2397 u106 106),Z7180,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3759⟩,⟨⟨(R u65 Z434 65),(R (R Z5226 u38 38) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,Z6410,Z1491,Z1491⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7426 u92 92),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,(R Z4106 u76 76)⟩,⟨⟨Z694,Z5583,Z694,Z694⟩,⟨Z1831,(R Z6655 u108 108),Z1831,Z1831⟩,(R u127 Z3166 127),Z4538⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4966 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z5863,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z6978 u92 92),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3524⟩,⟨⟨(R Z268 u22 22),Z5112,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1285,Z6156,Z1285,Z1285⟩,⟨Z2479,(R Z7236 u92 92),Z2479,Z2479⟩,Z3831⟩,⟨⟨Z502,(R Z5262 u84 84),Z502,Z502⟩,⟨Z1553,(R (R Z6468 u92 92) u104 104),Z1553,Z1553⟩,⟨(R u127 Z2834 127),(R Z7644 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4186⟩,⟨⟨(R u15 Z728 15),(R Z5653 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1919,(R Z6737 u94 94),Z1919,Z1919⟩,(R u63 Z3232 63),Z4690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5001 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1051 86),Z5995,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2326,Z7066,Z2326,Z2326⟩,Z3615⟩,⟨⟨Z300,Z5147,Z300,Z300⟩,⟨(R u122 Z1323 122),Z6210,(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨(R u113 Z2536 113),(R Z7296 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3895⟩,⟨⟨(R u79 Z557 79),(R Z5289 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),Z6536,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R (R Z7680 u92 92) u108 108),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,Z4350⟩,⟨⟨(R u79 Z749 79),(R Z5713 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1973 u104 104),(R Z6772 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u63 Z3268 63),(R Z4770 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5025 u38 38) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R Z6056 u92 92),Z1141,Z1141⟩,⟨(R u42 Z2360 42),(R Z7119 u94 94),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3665⟩,⟨⟨(R Z374 u24 24),Z5178,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1396,(R Z6266 u104 104),Z1396,Z1396⟩,⟨(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116),(R (R Z7338 u92 92) u108 108),(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116)⟩,Z4030⟩,⟨⟨(R u79 Z645 79),Z5487,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,Z6588,Z1787,Z1787⟩,⟨(R u63 Z3036 63),(R Z7759 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4458⟩,⟨⟨(R u15 Z766 15),(R (R Z5757 u38 38) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2038,(R Z6829 u94 94),Z2038,Z2038⟩,Z3372,(R Z4873 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4922 u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z886 u22 22),(R Z5810 u38 38),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u42 Z2143 42),(R Z6894 u104 104),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3467⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z5069 u84 84),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1247,(R Z6126 u94 94),Z1247,Z1247⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7186,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3763⟩,⟨⟨(R u65 Z446 65),(R Z5235 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1497 u94 94),(R Z6431 u108 108),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u86 Z2788 86),(R (R Z7469 u104 104) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z4130⟩,⟨⟨Z702,(R Z5599 u38 38),Z702,Z702⟩,⟨(R Z1892 u38 38),(R Z6676 u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3197,(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4973 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,Z5915,Z972,Z972⟩,⟨Z2247,(R (R Z7017 u104 104) u108 108),Z2247,Z2247⟩,Z3542⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5123,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1289,Z6174,Z1289,Z1289⟩,⟨(R u49 Z2510 49),(R Z7246 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3866⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5268 u38 38) u84 84) u100 100),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6480 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2849 127),(R Z7650 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4216 u84 84) u100 100)⟩,⟨⟨(R u15 Z734 15),Z5659,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1955,Z6749,Z1955,Z1955⟩,(R u63 Z3238 63),Z4718⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5008 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1058 86),Z6008,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2338,(R Z7096 u94 94),Z2338,Z2338⟩,Z3619⟩,⟨⟨(R u15 Z309 15),(R Z5152 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z6218,Z1341,Z1341⟩,⟨(R u49 Z2547 49),Z7301,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R Z3939 u38 38)⟩,⟨⟨Z580,(R Z5304 u84 84),Z580,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2932 49),(R (R Z7698 u94 94) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4370⟩,⟨⟨(R u79 Z753 79),(R Z5721 u38 38),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1978,(R Z6782 u94 94),Z1978,Z1978⟩,Z3317,(R Z4781 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5031 u76 76),Z141,Z141⟩,⟨(R Z1153 u24 24),(R Z6075 u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2376,Z7131,Z2376,Z2376⟩,Z3688⟩,⟨⟨(R Z379 u24 24),Z5187,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1402,Z6278,Z1402,Z1402⟩,⟨(R u49 Z2719 49),(R Z7345 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4050 u76 76)⟩,⟨⟨(R u79 Z656 79),Z5517,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1812 u100 100),(R Z6611 u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z3127 63),(R (R Z7823 u104 104) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4478 u38 38)⟩,⟨⟨(R u79 Z787 79),(R Z5764 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2048,(R (R Z6834 u94 94) u108 108),Z2048,Z2048⟩,Z3380,Z4880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4927 u76 76) u84 84) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z907 86),Z5828,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u42 Z2151 42),(R Z6910 u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3493⟩,⟨⟨(R u1 Z213 1),Z5090,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1257,Z6136,Z1257,Z1257⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7220 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3810⟩,⟨⟨Z462,(R Z5243 u84 84),Z462,Z462⟩,⟨Z1504,(R (R Z6452 u92 92) u94 94),Z1504,Z1504⟩,⟨(R Z2800 u114 114),(R (R Z7581 u94 94) u104 104),(R Z2800 u114 114),(R Z2800 u114 114)⟩,(R Z4150 u100 100)⟩,⟨⟨Z715,(R Z5613 u100 100),Z715,Z715⟩,⟨Z1897,Z6713,Z1897,Z1897⟩,Z3201,(R Z4586 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4980 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z995 u24 24) u52 52),Z5964,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u42 Z2255 42),(R Z7042 u94 94),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3559⟩,⟨⟨Z284,Z5134,Z284,Z284⟩,⟨Z1294,(R Z6188 u92 92),Z1294,Z1294⟩,⟨(R u49 Z2518 49),(R Z7260 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3875⟩,⟨⟨(R u15 Z518 15),(R (R Z5273 u84 84) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6495 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2859,(R (R Z7662 u92 92) u108 108),Z2859,Z2859⟩,(R Z4242 u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z5676 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1959,Z6755,Z1959,Z1959⟩,(R u63 Z3247 63),(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5015 u76 76) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z6016,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2347,(R Z7109 u92 92),Z2347,Z2347⟩,Z3635⟩,⟨⟨(R u79 Z328 79),(R Z5157 u38 38),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1357,Z6234,Z1357,Z1357⟩,⟨(R Z2619 u52 52),Z7322,(R Z2619 u52 52),(R Z2619 u52 52)⟩,(R Z3982 u84 84)⟩,⟨⟨Z587,Z5419,Z587,Z587⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6552 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2955 113),(R (R Z7718 u94 94) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4406⟩,⟨⟨Z758,Z5729,Z758,Z758⟩,⟨(R Z2024 u104 104),(R Z6819 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3324,(R Z4860 u100 100)⟩⟩,⟨⟨⟨Z159,(R Z5043 u76 76),Z159,Z159⟩,⟨(R u88 Z1162 88),(R Z6084 u108 108),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2383,(R Z7154 u104 104),Z2383,Z2383⟩,Z3719⟩,⟨⟨(R Z401 u104 104),(R (R Z5213 u38 38) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1411,Z6310,Z1411,Z1411⟩,⟨(R u113 Z2738 113),(R Z7351 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4074 u76 76)⟩,⟨⟨(R u79 Z660 79),Z5531,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,(R Z6632 u104 104),Z1817,Z1817⟩,(R u127 Z3151 127),Z4502⟩,⟨⟨(R u79 Z794 79),(R Z5775 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u42 Z2084 42),(R Z6841 u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3397,Z4898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4910 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5787 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2133 u106 106),(R Z6858 u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3434⟩,⟨⟨Z164,(R Z5053 u76 76),Z164,Z164⟩,⟨(R u88 (R u86 Z1222 86) 88),Z6108,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2394,(R Z7176 u92 92),Z2394,Z2394⟩,Z3741⟩,⟨⟨(R u1 Z423 1),(R Z5223 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1467,(R Z6402 u92 92),Z1467,Z1467⟩,⟨Z2753,Z7393,Z2753,Z2753⟩,(R Z4098 u76 76)⟩,⟨⟨Z691,(R Z5555 u38 38),Z691,Z691⟩,⟨Z1825,(R Z6640 u104 104),Z1825,Z1825⟩,(R u127 Z3163 127),Z4530⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4936 u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z5853,Z934,Z934⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R Z6971 u92 92) u94 94),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3517⟩,⟨⟨(R u65 Z239 65),Z5104,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1267,(R Z6150 u108 108),Z1267,Z1267⟩,⟨Z2476,(R (R Z7231 u92 92) u104 104),Z2476,Z2476⟩,Z3827⟩,⟨⟨(R u42 Z478 42),(R Z5257 u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1513,(R Z6462 u92 92),Z1513,Z1513⟩,⟨(R u63 Z2821 63),(R (R (R Z7638 u92 92) u94 94) u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z4170⟩,⟨⟨(R Z722 u94 94),Z5629,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1907,Z6727,Z1907,Z1907⟩,Z3211,Z4646⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4991 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1044 u22 22),Z5990,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2318,(R Z7056 u92 92),Z2318,Z2318⟩,Z3595⟩,⟨⟨(R u86 Z290 86),Z5140,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1305,Z6200,Z1305,Z1305⟩,⟨(R u113 Z2533 113),Z7279,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3884⟩,⟨⟨(R u79 Z551 79),(R (R Z5281 u38 38) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R (R Z6514 u94 94) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z7673 u92 92) u108 108),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z4326⟩,⟨⟨(R u79 Z746 79),(R (R Z5708 u38 38) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1970,(R Z6767 u92 92),Z1970,Z1970⟩,(R (R u127 (R Z3263 u123 123) 127) u128 128),Z4756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5021 u38 38) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z6042,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2354 42),(R Z7114 u92 92),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3645⟩,⟨⟨Z353,Z5167,Z353,Z353⟩,⟨(R (R Z1390 u92 92) u123 123),Z6256,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u113 Z2633 113),(R (R Z7332 u92 92) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z4006⟩,⟨⟨(R u15 Z622 15),(R Z5473 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z6576 u104 104),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u124 (R u122 Z3004 122) 124),(R Z7752 u104 104),(R u124 (R u122 Z3004 122) 124),(R u124 (R u122 Z3004 122) 124)⟩,(R Z4434 u38 38)⟩,⟨⟨(R u15 Z763 15),Z5751,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2035,(R (R Z6824 u92 92) u108 108),Z2035,Z2035⟩,Z3353,(R Z4867 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4917 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5795 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2138 42),Z6884,(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3456⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z5062 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1235,(R Z6122 u92 92),Z1235,Z1235⟩,⟨(R Z2399 u106 106),(R Z7181 u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3760⟩,⟨⟨(R u65 Z437 65),(R Z5229 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1494 u94 94),(R Z6423 u104 104),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7429 u92 92) u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,(R Z4110 u76 76)⟩,⟨⟨Z695,Z5587,Z695,Z695⟩,⟨Z1833,(R Z6656 u108 108),Z1833,Z1833⟩,Z3175,Z4542⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4968 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),Z5865,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2243 42),(R Z6980 u92 92),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3525⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5114,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1286,Z6164,Z1286,Z1286⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7240 u94 94),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3832⟩,⟨⟨(R Z506 u76 76),(R Z5264 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6472 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2840 127),(R (R Z7645 u92 92) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4194 u84 84)⟩,⟨⟨(R u15 Z730 15),(R Z5654 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1920,(R Z6741 u104 104),Z1920,Z1920⟩,(R u63 Z3234 63),Z4694⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5002 u76 76) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1052 86),Z6000,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2327,(R Z7070 u92 92),Z2327,Z2327⟩,Z3616⟩,⟨⟨(R u15 Z302 15),(R (R Z5148 u38 38) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u122 Z1324 122),Z6212,(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u113 Z2537 113),Z7297,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3903⟩,⟨⟨(R Z562 u76 76),(R Z5298 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6538,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2912,(R Z7688 u94 94),Z2912,Z2912⟩,Z4354⟩,⟨⟨(R u79 Z750 79),(R Z5714 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1974 u104 104),(R Z6774 u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 Z3272 63),(R (R Z4774 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5026 u38 38) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R Z6058 u94 94),Z1142,Z1142⟩,⟨(R u42 Z2361 42),(R (R Z7121 u94 94) u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3668⟩,⟨⟨(R Z376 u24 24),Z5179,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1397,Z6270,Z1397,Z1397⟩,⟨Z2700,(R Z7339 u92 92),Z2700,Z2700⟩,Z4034⟩,⟨⟨(R u79 Z646 79),Z5509,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,(R Z6603 u104 104),Z1788,Z1788⟩,⟨(R u63 Z3037 63),(R Z7761 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4466⟩,⟨⟨(R u15 Z767 15),(R (R Z5758 u38 38) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2039,(R Z6830 u94 94),Z2039,Z2039⟩,Z3373,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4923 u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u22 22),(R Z5811 u38 38),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u42 Z2145 42),(R Z6896 u108 108),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3488⟩,⟨⟨Z194,(R Z5070 u84 84),Z194,Z194⟩,⟨Z1248,(R Z6128 u94 94),Z1248,Z1248⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7191 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3764⟩,⟨⟨(R u65 Z449 65),(R Z5236 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R Z6432 u108 108),Z1499,Z1499⟩,⟨(R u86 Z2794 86),(R (R Z7567 u92 92) u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z4138⟩,⟨⟨Z704,Z5607,Z704,Z704⟩,⟨(R Z1893 u38 38),(R Z6682 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z3198 u58 58),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4974 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,Z5956,Z973,Z973⟩,⟨Z2249,(R Z7018 u104 104),Z2249,Z2249⟩,Z3543⟩,⟨⟨Z275,Z5127,Z275,Z275⟩,⟨Z1290,Z6182,Z1290,Z1290⟩,⟨(R u49 Z2511 49),(R Z7250 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3868⟩,⟨⟨(R Z510 u106 106),(R (R Z5269 u84 84) u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6486 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2850 127),(R (R Z7653 u92 92) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R u15 Z735 15),Z5660,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1956,(R Z6752 u92 92),Z1956,Z1956⟩,(R u63 Z3239 63),Z4726⟩⟩,⟨⟨⟨Z87,(R Z5011 u76 76),Z87,Z87⟩,⟨Z1075,(R Z6010 u108 108),Z1075,Z1075⟩,⟨Z2341,(R Z7100 u104 104),Z2341,Z2341⟩,Z3620⟩,⟨⟨(R u15 Z314 15),(R Z5153 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1343,Z6220,Z1343,Z1343⟩,⟨(R u49 Z2548 49),Z7303,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3959⟩,⟨⟨Z581,(R Z5307 u84 84),Z581,Z581⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6548,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z7705 u94 94) u104 104),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z4374⟩,⟨⟨(R u79 Z754 79),(R Z5724 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2001,(R Z6786 u104 104),Z2001,Z2001⟩,Z3318,(R Z4816 u100 100)⟩⟩,⟨⟨⟨Z147,(R Z5032 u76 76),Z147,Z147⟩,⟨(R Z1154 u24 24),Z6078,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2377,(R Z7132 u108 108),Z2377,Z2377⟩,Z3690⟩,⟨⟨(R u88 Z385 88),Z5189,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1405,Z6280,Z1405,Z1405⟩,⟨(R u113 Z2727 113),(R (R Z7346 u94 94) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u79 Z657 79),Z5520,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),(R Z6612 u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z3128 63),(R (R Z7825 u104 104) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4482⟩,⟨⟨(R u79 Z788 79),(R Z5765 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2049,(R Z6835 u94 94),Z2049,Z2049⟩,Z3392,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u114 114),Z5831,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u42 Z2154 42),Z6917,(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3495⟩,⟨⟨(R u65 Z221 65),(R Z5093 u38 38),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,Z6140,Z1259,Z1259⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7227 u92 92) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3813⟩,⟨⟨Z465,(R Z5244 u84 84),Z465,Z465⟩,⟨Z1506,(R Z6454 u92 92),Z1506,Z1506⟩,⟨(R u63 Z2808 63),(R Z7586 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,(R Z4153 u38 38)⟩,⟨⟨(R Z718 u94 94),(R Z5614 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1899,Z6714,Z1899,Z1899⟩,(R Z3202 u58 58),(R Z4602 u38 38)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4981 u76 76) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z996 u24 24) u52 52),Z5966,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u42 Z2257 42),(R Z7046 u104 104),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3566⟩,⟨⟨(R u86 Z285 86),Z5135,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1296,(R Z6190 u94 94),Z1296,Z1296⟩,⟨(R u49 Z2524 49),(R Z7265 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3878⟩,⟨⟨(R u15 Z519 15),(R (R Z5274 u84 84) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1606,(R Z6496 u94 94),Z1606,Z1606⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7665 u92 92),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,(R Z4250 u84 84)⟩,⟨⟨(R u79 Z742 79),(R Z5679 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1960,(R Z6757 u104 104),Z1960,Z1960⟩,(R u127 Z3254 127),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5016 u76 76) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1108 86),Z6024,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2348,(R Z7110 u92 92),Z2348,Z2348⟩,Z3639⟩,⟨⟨(R u79 Z331 79),(R Z5160 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1363,Z6242,Z1363,Z1363⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7324,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3990⟩,⟨⟨Z588,(R Z5422 u38 38),Z588,Z588⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2956 113),(R (R Z7723 u94 94) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4410⟩,⟨⟨(R u15 Z759 15),Z5731,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2025 u104 104),(R Z6820 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3325,(R Z4862 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z5044 u76 76),Z160,Z160⟩,⟨Z1181,Z6088,Z1181,Z1181⟩,⟨Z2384,Z7159,Z2384,Z2384⟩,Z3733⟩,⟨⟨Z406,(R Z5214 u84 84),Z406,Z406⟩,⟨Z1447,(R Z6323 u104 104),Z1447,Z1447⟩,⟨(R u113 Z2739 113),Z7360,(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R Z4078 u76 76)⟩,⟨⟨Z671,(R Z5532 u100 100),Z671,Z671⟩,⟨Z1819,(R (R Z6634 u104 104) u108 108),Z1819,Z1819⟩,(R u127 Z3152 127),Z4510⟩,⟨⟨Z811,(R Z5778 u100 100),Z811,Z811⟩,⟨Z2096,(R Z6843 u108 108),Z2096,Z2096⟩,Z3399,(R (R Z4904 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4911 u76 76) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5791 u38 38),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2134 u106 106),(R (R Z6864 u104 104) u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3451⟩,⟨⟨Z165,(R Z5059 u84 84),Z165,Z165⟩,⟨(R u88 (R u86 Z1223 86) 88),Z6112,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2395 u106 106),(R Z7177 u94 94),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3756⟩,⟨⟨(R u1 Z426 1),(R Z5224 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,(R Z6404 u92 92),Z1470,Z1470⟩,⟨Z2755,(R Z7412 u94 94),Z2755,Z2755⟩,(R Z4100 u76 76)⟩,⟨⟨Z692,Z5573,Z692,Z692⟩,⟨Z1827,(R Z6647 u104 104),Z1827,Z1827⟩,(R u127 Z3164 127),Z4532⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4957 u38 38) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z5857,Z935,Z935⟩,⟨(R Z2237 u108 108),(R Z6972 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3521⟩,⟨⟨Z244,(R Z5106 u38 38),Z244,Z244⟩,⟨Z1282,(R Z6151 u108 108),Z1282,Z1282⟩,⟨Z2477,(R Z7232 u92 92),Z2477,Z2477⟩,Z3829⟩,⟨⟨Z480,(R (R Z5258 u84 84) u100 100),Z480,Z480⟩,⟨Z1516,(R Z6464 u92 92),Z1516,Z1516⟩,⟨(R u63 Z2824 63),(R (R Z7639 u92 92) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z4174⟩,⟨⟨(R Z723 u94 94),Z5639,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1911,Z6731,Z1911,Z1911⟩,(R u122 Z3220 122),Z4678⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4993 u38 38) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1046 u22 22),Z5991,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2319,(R Z7057 u94 94),Z2319,Z2319⟩,Z3613⟩,⟨⟨(R u86 Z293 86),Z5144,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1314 u58 58),(R Z6206 u104 104),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u113 Z2534 113),(R Z7283 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3885⟩,⟨⟨(R u79 Z555 79),(R (R Z5282 u38 38) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R (R Z6516 u94 94) u108 108),Z1629,Z1629⟩,⟨(R u116 Z2886 116),(R Z7676 u92 92),(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R Z4334 u38 38)⟩,⟨⟨(R u79 Z747 79),(R Z5709 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1971 u104 104),(R Z6768 u94 94),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u63 Z3266 63),Z4757⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5023 u38 38) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z6050,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u42 Z2355 42),(R Z7116 u92 92),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3661⟩,⟨⟨Z360,Z5168,Z360,Z360⟩,⟨(R (R Z1392 u92 92) u123 123),Z6258,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u113 Z2636 113),(R Z7333 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R Z4012 u100 100)⟩,⟨⟨(R u15 Z630 15),(R Z5477 u38 38),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6583 u108 108),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u122 (R (R Z3016 u106 106) u114 114) 122),(R Z7754 u108 108),(R u122 (R (R Z3016 u106 106) u114 114) 122),(R u122 (R (R Z3016 u106 106) u114 114) 122)⟩,Z4450⟩,⟨⟨(R u15 Z764 15),(R (R Z5753 u38 38) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2036,(R Z6825 u92 92),Z2036,Z2036⟩,Z3357,(R Z4868 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4918 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,(R Z5803 u38 38),Z864,Z864⟩,⟨(R u42 Z2140 42),(R Z6889 u92 92),(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3458⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z5063 u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1236,(R Z6123 u92 92),Z1236,Z1236⟩,⟨Z2401,(R Z7183 u108 108),Z2401,Z2401⟩,Z3761⟩,⟨⟨(R u65 Z440 65),(R Z5231 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1495 u94 94),(R Z6424 u104 104),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7437 u94 94) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,(R Z4118 u76 76)⟩,⟨⟨Z696,Z5597,Z696,Z696⟩,⟨Z1836,Z6660,Z1836,Z1836⟩,Z3177,Z4550⟩⟩,⟨⟨⟨Z35,(R (R Z4969 u76 76) u100 100),Z35,Z35⟩,⟨(R Z966 u84 84),Z5870,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2244 42),(R (R Z6985 u94 94) u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3536⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5115,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1287,Z6170,Z1287,Z1287⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7241 u94 94) u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3854⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5265 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6474 u92 92) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2846 127),(R Z7646 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4206 u84 84)⟩,⟨⟨(R u15 Z731 15),Z5655,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1922,(R Z6743 u108 108),Z1922,Z1922⟩,(R u63 Z3235 63),Z4706⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5003 u38 38) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1053 86),(R Z6003 u104 104),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2328,(R Z7071 u94 94),Z2328,Z2328⟩,Z3617⟩,⟨⟨(R u15 Z305 15),(R Z5149 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u122 Z1334 122),(R Z6214 u108 108),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R u113 Z2538 113),Z7299,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R Z3907 u84 84)⟩,⟨⟨Z567,(R Z5299 u84 84),Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6543 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2927 49),(R (R Z7690 u94 94) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4358⟩,⟨⟨(R u79 Z751 79),(R Z5716 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1976 u104 104),Z6777,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 Z3273 63),(R (R Z4775 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5028 u38 38) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,Z6062,Z1145,Z1145⟩,⟨Z2364,(R (R Z7123 u94 94) u108 108),Z2364,Z2364⟩,Z3670⟩,⟨⟨(R Z377 u24 24),Z5183,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1399,(R Z6274 u108 108),Z1399,Z1399⟩,⟨(R u49 Z2706 49),(R Z7341 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z4038⟩,⟨⟨(R u79 Z647 79),Z5510,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,(R Z6604 u104 104),Z1808,Z1808⟩,⟨Z3124,(R (R Z7777 u104 104) u108 108),Z3124,Z3124⟩,Z4470⟩,⟨⟨(R u15 Z768 15),(R Z5762 u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2040,(R Z6831 u94 94),Z2040,Z2040⟩,Z3375,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4924 u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z888,(R Z5813 u38 38),Z888,Z888⟩,⟨(R u42 Z2147 42),(R Z6905 u92 92),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3489⟩,⟨⟨(R u1 Z200 1),(R Z5072 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,Z6130,Z1254,Z1254⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7195 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3765⟩,⟨⟨(R u65 Z452 65),(R (R Z5237 u84 84) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1501,Z6436,Z1501,Z1501⟩,⟨(R u86 Z2795 86),(R (R Z7571 u92 92) u104 104),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z4142⟩,⟨⟨Z708,(R (R Z5608 u38 38) u100 100),Z708,Z708⟩,⟨(R Z1894 u38 38),(R Z6684 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z3199 u58 58),(R Z4570 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4975 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z978,Z5960,Z978,Z978⟩,⟨Z2251,(R Z7027 u108 108),Z2251,Z2251⟩,Z3553⟩,⟨⟨(R u86 Z276 86),(R Z5128 u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1291,Z6184,Z1291,Z1291⟩,⟨(R u49 Z2514 49),(R Z7252 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3873⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5271 u84 84) u100 100),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6488 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2852 127),(R (R Z7655 u92 92) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4234 u84 84)⟩,⟨⟨(R u15 Z737 15),Z5662,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1957,(R Z6753 u94 94),Z1957,Z1957⟩,(R u63 Z3241 63),(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5012 u38 38) u76 76) u100 100),Z88,Z88⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z6011 u108 108),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2344,(R (R Z7107 u92 92) u94 94),Z2344,Z2344⟩,Z3632⟩,⟨⟨(R u15 Z317 15),(R Z5154 u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1355,Z6226,Z1355,Z1355⟩,⟨(R u49 Z2551 49),Z7305,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R Z3974 u76 76)⟩,⟨⟨Z585,(R Z5309 u84 84),Z585,Z585⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6550 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R (R Z7713 u94 94) u104 104) u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z4378⟩,⟨⟨(R u79 Z755 79),Z5727,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2015,(R Z6807 u94 94),Z2015,Z2015⟩,Z3320,(R Z4849 u100 100)⟩⟩,⟨⟨⟨Z153,(R Z5033 u76 76),Z153,Z153⟩,⟨(R u88 Z1156 88),Z6080,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2378,Z7133,Z2378,Z2378⟩,Z3697⟩,⟨⟨(R u88 Z391 88),Z5191,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1406,Z6286,Z1406,Z1406⟩,⟨(R u113 Z2731 113),(R (R Z7348 u94 94) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,(R Z4066 u76 76)⟩,⟨⟨(R u79 Z658 79),Z5521,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u100 100),Z6616,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3137 63),Z4494⟩,⟨⟨(R u79 Z792 79),(R Z5767 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2050,(R Z6837 u94 94),Z2050,Z2050⟩,Z3393,Z4890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4931 u76 76) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z5832,Z917,Z917⟩,⟨Z2191,(R Z6920 u92 92),Z2191,Z2191⟩,Z3496⟩,⟨⟨(R u65 Z227 65),Z5094,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,(R Z6143 u104 104),Z1260,Z1260⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7228 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3816⟩,⟨⟨Z471,(R Z5246 u84 84),Z471,Z471⟩,⟨Z1507,(R Z6456 u92 92),Z1507,Z1507⟩,⟨(R u63 Z2811 63),(R (R Z7633 u92 92) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,(R Z4154 u38 38)⟩,⟨⟨Z719,(R Z5617 u38 38),Z719,Z719⟩,⟨Z1900,(R Z6719 u92 92),Z1900,Z1900⟩,(R Z3203 u58 58),(R Z4606 u38 38)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4982 u38 38) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5982 u92 92),Z1023,Z1023⟩,⟨Z2260,Z7047,Z2260,Z2260⟩,Z3575⟩,⟨⟨(R u86 Z287 86),Z5137,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1299,(R Z6192 u94 94),Z1299,Z1299⟩,⟨(R u113 Z2530 113),(R (R Z7273 u104 104) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3879⟩,⟨⟨(R u15 Z525 15),(R (R Z5276 u84 84) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1618,(R Z6500 u94 94),Z1618,Z1618⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R (R Z7668 u92 92) u104 104) u108 108),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z4314⟩,⟨⟨(R u79 Z743 79),Z5694,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1967,(R Z6759 u108 108),Z1967,Z1967⟩,(R u127 Z3255 127),(R (R Z4741 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5017 u76 76) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1112 86),Z6032,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2349 42),(R (R Z7111 u92 92) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3641⟩,⟨⟨(R u79 Z335 79),(R Z5161 u38 38),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,(R Z6246 u92 92),Z1364,Z1364⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7325 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3994⟩,⟨⟨Z590,Z5431,Z590,Z590⟩,⟨Z1712,Z6556,Z1712,Z1712⟩,⟨(R u113 Z2958 113),(R Z7734 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4418⟩,⟨⟨(R u15 Z760 15),Z5739,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2027 u104 104),(R Z6821 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3326,(R Z4863 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z5046 u76 76),Z161,Z161⟩,⟨(R u88 (R u86 Z1210 86) 88),Z6102,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2388,(R Z7163 u108 108),Z2388,Z2388⟩,Z3735⟩,⟨⟨(R u1 Z414 1),(R Z5218 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R Z6330 u108 108),Z1452,Z1452⟩,⟨(R u113 Z2743 113),Z7371,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨Z688,(R Z5533 u38 38),Z688,Z688⟩,⟨Z1820,(R (R Z6635 u104 104) u108 108),Z1820,Z1820⟩,(R u127 Z3153 127),(R Z4514 u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5779 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2109,Z6846,Z2109,Z2109⟩,Z3405,(R Z4906 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4912 u38 38) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5792 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2135,(R Z6867 u104 104),Z2135,Z2135⟩,Z3452⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z5060 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z6118,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2396 u106 106),Z7178,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3758⟩,⟨⟨Z429,(R (R Z5225 u84 84) u100 100),Z429,Z429⟩,⟨Z1471,(R Z6408 u94 94),Z1471,Z1471⟩,⟨(R Z2775 u22 22),(R (R Z7423 u92 92) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,(R Z4102 u76 76)⟩,⟨⟨Z693,Z5580,Z693,Z693⟩,⟨Z1829,(R Z6654 u108 108),Z1829,Z1829⟩,(R u127 Z3165 127),Z4534⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4962 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,Z5859,Z941,Z941⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R Z6977 u92 92) u108 108),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3522⟩,⟨⟨Z247,Z5110,Z247,Z247⟩,⟨Z1283,(R Z6152 u108 108),Z1283,Z1283⟩,⟨Z2478,(R (R Z7233 u92 92) u108 108),Z2478,Z2478⟩,Z3830⟩,⟨⟨Z491,(R (R Z5259 u38 38) u84 84),Z491,Z491⟩,⟨Z1519,(R (R Z6466 u92 92) u104 104),Z1519,Z1519⟩,⟨(R u63 Z2826 63),(R Z7643 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4178⟩,⟨⟨(R u15 Z726 15),Z5647,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1918,(R Z6736 u92 92),Z1918,Z1918⟩,(R (R Z3227 u94 94) u128 128),Z4680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4996 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1048 u22 22),Z5992,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2321,(R Z7063 u108 108),Z2321,Z2321⟩,Z3614⟩,⟨⟨Z295,Z5145,Z295,Z295⟩,⟨Z1322,(R Z6207 u104 104),Z1322,Z1322⟩,⟨(R u113 Z2535 113),Z7294,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3886⟩,⟨⟨(R u79 Z556 79),(R Z5288 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),Z6535,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R Z7678 u92 92) u108 108),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z4338⟩,⟨⟨(R u79 Z748 79),(R Z5711 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1972 u104 104),Z6770,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u63 Z3267 63),(R Z4759 u38 38)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5024 u38 38) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R Z6054 u92 92),Z1129,Z1129⟩,⟨Z2358,(R Z7118 u94 94),Z2358,Z2358⟩,Z3663⟩,⟨⟨Z366,Z5169,Z366,Z366⟩,⟨Z1395,Z6262,Z1395,Z1395⟩,⟨(R u124 (R u116 Z2678 116) 124),(R (R Z7336 u92 92) u104 104),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,(R Z4014 u38 38)⟩,⟨⟨(R u15 Z634 15),(R Z5478 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R Z6584 u108 108),Z1765,Z1765⟩,⟨(R u63 Z3031 63),Z7755,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4454⟩,⟨⟨(R u15 Z765 15),(R (R Z5755 u38 38) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2037,(R Z6827 u92 92),Z2037,Z2037⟩,Z3359,(R Z4872 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4920 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u22 22),(R Z5807 u38 38),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u42 Z2141 42),(R Z6890 u94 94),(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3465⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z5064 u38 38) u84 84),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1241,(R Z6124 u92 92),Z1241,Z1241⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7184,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3762⟩,⟨⟨(R u65 Z441 65),(R Z5232 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1496 u94 94),(R Z6430 u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7442 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,(R Z4122 u84 84)⟩,⟨⟨Z697,(R Z5598 u100 100),Z697,Z697⟩,⟨Z1871,(R Z6674 u108 108),Z1871,Z1871⟩,Z3185,(R (R Z4554 u38 38) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4970 u38 38) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z5883,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2246 42),(R (R Z6987 u94 94) u108 108),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3540⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5116,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1288,Z6172,Z1288,Z1288⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7244 u94 94),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3861⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5267 u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6476 u92 92) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2847 127),(R (R Z7647 u92 92) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4210 u84 84)⟩,⟨⟨(R u15 Z732 15),Z5657,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z6744,Z1923,Z1923⟩,(R u63 Z3237 63),Z4710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5006 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1057 86),(R Z6004 u104 104),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2329,(R Z7095 u92 92),Z2329,Z2329⟩,Z3618⟩,⟨⟨(R u15 Z308 15),(R Z5151 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z6216 u108 108),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z7300 u104 104),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3931⟩,⟨⟨Z579,(R Z5300 u84 84),Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6544 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2930 49),(R (R Z7692 u94 94) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4366⟩,⟨⟨(R u79 Z752 79),(R Z5717 u38 38),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,(R Z6781 u92 92),Z1977,Z1977⟩,(R u63 Z3274 63),(R Z4780 u84 84)⟩⟩,⟨⟨⟨Z139,(R Z5030 u76 76),Z139,Z139⟩,⟨(R Z1150 u24 24),Z6070,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2367 42),(R Z7126 u94 94),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3686⟩,⟨⟨(R Z378 u24 24),Z5186,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1400,(R Z6276 u108 108),Z1400,Z1400⟩,⟨(R u49 Z2707 49),(R Z7343 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4046⟩,⟨⟨(R u79 Z648 79),(R Z5512 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,(R Z6610 u108 108),Z1809,Z1809⟩,⟨(R u63 Z3126 63),(R (R Z7818 u104 104) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u79 Z786 79),(R Z5763 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2047,(R (R Z6832 u94 94) u104 104),Z2047,Z2047⟩,Z3378,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4926 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z889 u22 22),Z5824,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u42 Z2149 42),(R Z6906 u94 94),(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3491⟩,⟨⟨(R u1 Z201 1),Z5088,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1256,Z6132,Z1256,Z1256⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7216 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3792⟩,⟨⟨Z459,(R (R Z5238 u38 38) u84 84),Z459,Z459⟩,⟨Z1503,(R (R Z6450 u92 92) u94 94),Z1503,Z1503⟩,⟨(R u86 Z2799 86),(R (R Z7573 u92 92) u108 108),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z4146⟩,⟨⟨Z710,(R Z5609 u100 100),Z710,Z710⟩,⟨(R Z1896 u38 38),Z6696,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z3200 u58 58),(R Z4574 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4979 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,Z5962,Z984,Z984⟩,⟨(R u42 Z2253 42),(R Z7041 u92 92),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3557⟩,⟨⟨(R u86 Z281 86),(R Z5129 u38 38),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1293,(R Z6186 u92 92),Z1293,Z1293⟩,⟨(R u49 Z2515 49),(R Z7258 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3874⟩,⟨⟨Z512,(R (R Z5272 u84 84) u100 100),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6494 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2855,(R Z7658 u92 92),Z2855,Z2855⟩,(R Z4238 u84 84)⟩,⟨⟨(R u15 Z739 15),(R Z5671 u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1958,Z6754,Z1958,Z1958⟩,(R u63 Z3244 63),(R (R Z4734 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5013 u76 76) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z6012 u108 108),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2345,(R Z7108 u92 92),Z2345,Z2345⟩,Z3633⟩,⟨⟨(R u15 Z320 15),(R Z5156 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,Z6228,Z1356,Z1356⟩,⟨(R u49 Z2610 49),(R Z7321 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3978⟩,⟨⟨Z586,(R Z5311 u84 84),Z586,Z586⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6551 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7714 u94 94) u104 104),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R Z4386 u38 38)⟩,⟨⟨(R u79 Z757 79),Z5728,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2022,(R (R Z6818 u92 92) u94 94),Z2022,Z2022⟩,Z3321,(R (R Z4859 u38 38) u100 100)⟩⟩,⟨⟨⟨Z158,(R Z5042 u76 76),Z158,Z158⟩,⟨(R u88 Z1159 88),(R Z6082 u108 108),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2382,(R (R Z7153 u104 104) u108 108),Z2382,Z2382⟩,Z3701⟩,⟨⟨(R u88 Z396 88),(R Z5210 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1408,(R Z6302 u92 92),Z1408,Z1408⟩,⟨(R u113 Z2732 113),(R Z7349 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,(R Z4070 u76 76)⟩,⟨⟨(R u79 Z659 79),(R Z5523 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u100 100),(R Z6631 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z3140 63),Z4498⟩,⟨⟨(R u79 Z793 79),(R Z5774 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2053 u38 38),Z6839,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3395,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4933 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z5834,Z922,Z922⟩,⟨Z2212,(R Z6921 u94 94),Z2212,Z2212⟩,Z3498⟩,⟨⟨(R u65 Z237 65),Z5102,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,Z6146,Z1262,Z1262⟩,⟨Z2454,(R Z7229 u92 92),Z2454,Z2454⟩,Z3817⟩,⟨⟨(R u42 Z472 42),(R Z5247 u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1510,(R Z6458 u92 92),Z1510,Z1510⟩,⟨(R u63 Z2814 63),(R (R Z7635 u92 92) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4155 u38 38)⟩,⟨⟨(R Z720 u94 94),(R Z5621 u38 38),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1905,(R Z6720 u94 94),Z1905,Z1905⟩,(R u122 Z3208 122),(R Z4610 u38 38)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4987 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1037,(R Z5984 u92 92),Z1037,Z1037⟩,⟨Z2295,(R Z7048 u108 108),Z2295,Z2295⟩,Z3579⟩,⟨⟨Z288,(R Z5138 u100 100),Z288,Z288⟩,⟨Z1300,Z6194,Z1300,Z1300⟩,⟨(R u113 Z2531 113),(R Z7276 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3880⟩,⟨⟨(R u15 Z531 15),(R (R Z5277 u38 38) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1619,(R (R Z6507 u94 94) u104 104),Z1619,Z1619⟩,⟨(R Z2883 u24 24),(R (R Z7669 u92 92) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z4318⟩,⟨⟨(R u79 Z744 79),Z5704,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1968,Z6762,Z1968,Z1968⟩,(R u127 Z3256 127),(R (R Z4742 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5018 u76 76) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z6034,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2351,(R Z7112 u92 92),Z2351,Z2351⟩,Z3642⟩,⟨⟨(R u79 Z344 79),(R Z5162 u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1388 u92 92),(R Z6250 u94 94),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7328,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3998⟩,⟨⟨Z618,Z5443,Z618,Z618⟩,⟨(R Z1735 u38 38),Z6562,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 (R u122 Z2992 122) 124),(R Z7736 u108 108),(R u124 (R u122 Z2992 122) 124),(R u124 (R u122 Z2992 122) 124)⟩,Z4422⟩,⟨⟨(R u15 Z761 15),Z5747,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2028 u104 104),(R (R Z6822 u92 92) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3327,(R Z4864 u100 100)⟩⟩,⟨⟨⟨Z162,(R Z5047 u76 76),Z162,Z162⟩,⟨(R u88 (R u86 Z1211 86) 88),Z6104,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2389,Z7173,Z2389,Z2389⟩,Z3737⟩,⟨⟨(R u1 Z415 1),(R Z5219 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R Z6331 u108 108),Z1464,Z1464⟩,⟨(R u113 Z2744 113),Z7375,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R (R Z4085 u38 38) u76 76)⟩,⟨⟨Z689,Z5536,Z689,Z689⟩,⟨Z1822,(R (R Z6636 u104 104) u108 108),Z1822,Z1822⟩,(R u127 Z3154 127),(R Z4518 u38 38)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5783 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2130 u106 106),(R Z6849 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3418,(R Z4908 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19837 ok19837)
