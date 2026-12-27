import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136353804124246) (lf 57349) (lf 57349)) (node (lf 100617462112403) (lf 129749620613180) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415315) (lf 1098959680723976212) (lf 135804250415315) (lf 135804250415315)) (lf 1153060609606975708)) (node (node (lf 9887797112474035109892) (lf 117661166649416) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362543157) (lf 1099008066416705644) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 1098989367538040868) (lf 778327) (lf 778327)) (lf 3195173)) (node (node (lf 10330573028833030750216) (lf 105014500835340) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 125358017413252) (lf 828737105206640648) (lf 125358017413252) (lf 125358017413252)) (node (lf 139104396091627) (lf 990889780730888242) (lf 139104396091627) (lf 139104396091627)) (lf 3244397)) (node (node (lf 3691372583) (lf 118760074313764) (lf 3691372583) (lf 3691372583)) (node (lf 6241755149) (lf 909828284765110284) (lf 6241755149) (lf 6241755149)) (node (lf 1117027414004498612) (lf 1062970465587101788) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 8855247889082935050268))) (node (node (node (lf 1409359877) (lf 102266661453876) (lf 1409359877) (lf 1409359877)) (node (lf 64325524299827) (lf 1098987168514957382) (lf 64325524299827) (lf 64325524299827)) (node (lf 729161) (lf 801731996492808228) (lf 729161) (lf 729161)) (lf 2056431)) (node (node (lf 1140957193) (lf 117661569302606) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261812) (lf 6789068426640514777096) (lf 136352328261812) (lf 136352328261812)) (node (lf 133056612319460) (lf 7969759143044550311974) (lf 133056612319460) (lf 133056612319460)) (lf 3359035)) (node (node (lf 33537051025421) (lf 122610311200780) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023109831) (lf 909801898499457032) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 891813888269008952) (lf 16175194343) (lf 16175194343)) (lf 3391869)) (node (node (lf 7046897703) (lf 105014501015590) (lf 7046897703) (lf 7046897703)) (node (lf 1071978770998018190) (lf 115455700910092) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2039929) (lf 138548935098396))) (node (node (node (lf 11208351879) (lf 9150449851752004452406) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 972892974609006674) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139083) (lf 891810587452260388) (lf 138003542139083) (lf 138003542139083)) (lf 17249050873)) (node (node (lf 14161436819) (lf 138554572243056) (lf 14161436819) (lf 14161436819)) (node (lf 33539064504349) (lf 990866690986508296) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911015) (lf 1062940778772791334) (lf 16040911015) (lf 16040911015)) (lf 3244363)) (node (node (lf 778273) (lf 122605479100436) (lf 778273) (lf 778273)) (node (lf 7047028745) (lf 828743699054886924) (lf 7047028745) (lf 7047028745)) (node (lf 1990771) (lf 1062950674377801784) (lf 1990771) (lf 1990771)) (lf 1179664)) (node (node (lf 128655344099466) (lf 1099000915765919782) (lf 128655344099466) (lf 128655344099466)) (node (lf 1513271052682723344) (lf 972858889278357524) (lf 1513271052682723344) (lf 1513271052682723344)) (lf 1153058410315055288) (lf 105565330604086))) (node (node (node (lf 109960827576454) (lf 9298276008120105762874) (lf 109960827576454) (lf 109960827576454)) (node (lf 100617327796375) (lf 1062968266563772504) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 111055640952868) (lf 8389369933) (lf 8389369933)) (lf 3195149)) (node (node (lf 1237015) (lf 945830694914506760) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 7748398197666958622728) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 8117396148228301717546) (lf 16846266603) (lf 16846266603)) (lf 3391835)) (node (node (lf 1564823) (lf 1098959680724262932) (lf 1564823) (lf 1564823)) (node (lf 120410282221707) (lf 129749620129804) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528306159669) (lf 134148204068924) (lf 66528306159669) (lf 66528306159669)) (lf 117657408552976)) (node (node (lf 16174817425) (lf 1099000916571226162) (lf 16174817425) (lf 16174817425)) (node (lf 6241853523) (lf 7969795161945964691476) (lf 6241853523) (lf 6241853523)) (lf 68727329366109) (lf 1572928)))) (node (node (node (node (lf 155655) (lf 2031736) (lf 155655) (lf 155655)) (node (lf 837769598330101906) (lf 909835982755938374) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 135804250415255) (lf 945837292588253204) (lf 135804250415255) (lf 135804250415255)) (lf 1056887)) (node (node (lf 5301985295) (lf 138551887888456) (lf 5301985295) (lf 5301985295)) (node (lf 8120639541) (lf 828737101985054728) (lf 8120639541) (lf 8120639541)) (node (lf 1827023) (lf 1062964968028782628) (lf 1827023) (lf 1827023)) (lf 3326245)) (node (node (lf 6107389979) (lf 122607894986764) (lf 6107389979) (lf 6107389979)) (node (lf 47834058006599) (lf 909801896486076424) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507057823949) (lf 9002920932959310135346) (lf 132507057823949) (lf 132507057823949)) (lf 3482023)) (node (node (lf 127005875364007) (lf 122610311200804) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906480331) (lf 1062950674377408524) (lf 15906480331) (lf 15906480331)) (lf 8121147447) (lf 105563585773596))) (node (node (node (lf 2483200005) (lf 9150449850652492824628) (lf 2483200005) (lf 2483200005)) (node (lf 33538930286629) (lf 972888583004946506) (lf 33538930286629) (lf 33538930286629)) (node (lf 136354006221000) (lf 909818389160312868) (lf 136354006221000) (lf 136354006221000)) (lf 2023647)) (node (node (lf 1204243) (lf 131955220676686) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 8117233999950018412552) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 828753594928267302) (lf 7047258149) (lf 7047258149)) (lf 3375425)) (node (node (lf 51131384569869) (lf 129749620613132) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035941177416278150) (lf 945830695518486536) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040943791) (lf 909828286778523704) (lf 16040943791) (lf 16040943791)) (lf 3539327)) (node (node (lf 7046733833) (lf 1004413778718703654) (lf 7046733833) (lf 7046733833)) (node (lf 5302231057) (lf 120953259130892) (lf 5302231057) (lf 5302231057)) (lf 113643749955258445145505848) (lf 109962840309806))) (node (node (node (lf 13356032135) (lf 119858981978166) (lf 13356032135) (lf 13356032135)) (node (lf 1098979476296319124) (lf 115455701016658) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407855771) (lf 1062947375842476068) (lf 138003407855771) (lf 138003407855771)) (lf 17249018049)) (node (node (lf 237589) (lf 666607518017028104) (lf 237589) (lf 237589)) (node (lf 68723839311925) (lf 6272640657369000624136) (lf 68723839311925) (lf 68723839311925)) (node (lf 1108016365720617126) (lf 909818391173873702) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211601)) (node (node (lf 778263) (lf 1004413777510744084) (lf 778263) (lf 778263)) (node (lf 119310502125705) (lf 972858889278226444) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577896691) (lf 972888576092618812) (lf 16577896691) (lf 16577896691)) (lf 98965710602256)) (node (node (lf 11142328850567594819598) (lf 1004423674591936554) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6107586579) (lf 1098959680723779604) (lf 6107586579) (lf 6107586579)) (lf 8255135803) (lf 1490998))) (node (node (node (lf 5033271307) (lf 113262583201856) (lf 5033271307) (lf 5033271307)) (node (lf 7010591510958326464662) (lf 1099000919121363032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766861) (lf 6979813412) (lf 139103053766861) (lf 139103053766861)) (lf 3326221)) (node (node (lf 12282159251) (lf 990866691188293640) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 6789203534629336137736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943787) (lf 7969903260431649685546) (lf 16040943787) (lf 16040943787)) (lf 3318163)) (node (node (lf 8191210140627507527822) (lf 122606955348004) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314768011) (lf 891803990382395404) (lf 129207314768011) (lf 129207314768011)) (node (lf 8389566517) (lf 1062958370959196230) (lf 8389566517) (lf 8389566517)) (lf 138548129792016)) (node (node (lf 131954281660560) (lf 972882535221231672) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241804309) (lf 828743699323617300) (lf 6241804309) (lf 6241804309)) (lf 114852675792889672658419804) (lf 113263120072776)))) (node (node (node (node (lf 1138821) (lf 9297969756748374245422) (lf 1138821) (lf 1138821)) (node (lf 1089973376620322962) (lf 972886377539240006) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798002144061571222) (lf 8707836061681529323540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 909407)) (node (node (lf 13892722831) (lf 117661435084876) (lf 13892722831) (lf 13892722831)) (node (lf 991289) (lf 990866690986311688) (lf 991289) (lf 991289)) (node (lf 942187) (lf 1098997064119549988) (lf 942187) (lf 942187)) (lf 3359023)) (node (node (lf 14698127515) (lf 111057050353676) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504451858438) (lf 74773770502152) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1135039063399416036) (lf 1098976173398753330) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375481)) (node (node (lf 126456052433063) (lf 129749620613156) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695823) (lf 6979813388) (lf 1695823) (lf 1695823)) (lf 16712130775) (lf 8043681221830785957916))) (node (node (node (lf 1105927) (lf 113261777895476) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 1004423676739420234) (lf 64325255864357) (lf 64325255864357)) (node (lf 136354006221000) (lf 1062940778772611108) (lf 136354006221000) (lf 136354006221000)) (lf 9445859000902036996286)) (node (node (lf 10134659219) (lf 119861129461846) (lf 10134659219) (lf 10134659219)) (node (lf 855786745484361882) (lf 747672307484622856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 7969822193439333613606) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 121506840682645) (lf 105013292859412) (lf 121506840682645) (lf 121506840682645)) (node (lf 5973286983) (lf 8707836055084459556872) (lf 5973286983) (lf 5973286983)) (node (lf 8855513644349823500462) (lf 945857083797553208) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 8043483056850111528976)) (node (node (lf 1342130966965346314) (lf 1004421475300212774) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 7583932489) (lf 134148204068876) (lf 7583932489) (lf 7583932489)) (lf 141303956283609) (lf 105565196386356))) (node (node (node (lf 4899086345) (lf 9150449853951027707962) (lf 4899086345) (lf 4899086345)) (node (lf 1499191) (lf 1098993765584724050) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 909828284765110308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3187075)) (node (node (lf 99516339626131) (lf 860278797419986952) (lf 99516339626131) (lf 99516339626131)) (node (lf 11658900736126696767540) (lf 7748380183268449107976) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7584161865) (lf 972868785957175334) (lf 7584161865) (lf 7584161865)) (lf 3342673)) (node (node (lf 1319055) (lf 972858889748545556) (lf 1319055) (lf 1319055)) (node (lf 12175256455500821782538) (lf 91262015537164) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16577880275) (lf 990910671452045372) (lf 16577880275) (lf 16577880275)) (lf 8043681215233716191248)) (node (node (lf 11745419407) (lf 122607492366386) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 747678906030800916) (lf 133605361377491) (lf 133605361377491)) (lf 16980598971) (lf 112162668904506))) (node (node (node (lf 11476885643) (lf 138551351017536) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 1062972122370768988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944780) (lf 972886377069330468) (lf 138553297944780) (lf 138553297944780)) (lf 3490073)) (node (node (lf 14429905047) (lf 1062924286098661384) (lf 14429905047) (lf 14429905047)) (node (lf 17248559289) (lf 801715507442368520) (lf 17248559289) (lf 17248559289)) (node (lf 9224444023324234301610) (lf 1098971775352242218) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923)) (node (node (lf 4362346513) (lf 12818284580) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173263995018) (lf 1062940778772611084) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104664576181) (lf 972892975212986450) (lf 139104664576181) (lf 139104664576181)) (lf 112160655638556)) (node (node (lf 32439284441139) (lf 122607895380024) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852466197) (lf 828743702276407316) (lf 7852466197) (lf 7852466197)) (lf 139105067245789) (lf 138551887888456)))) (node (node (node (node (lf 1204363) (lf 7084369478396991160372) (lf 1204363) (lf 1204363)) (node (lf 31339638579221) (lf 108858631249990) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901719) (lf 1062930883168501780) (lf 8120901719) (lf 8120901719)) (lf 2105583)) (node (node (lf 13892706439) (lf 131955086458956) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184565) (lf 666607514057605128) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990885) (lf 129749620686884) (lf 1990885) (lf 1990885)) (lf 3359031)) (node (node (lf 14698111115) (lf 118760074313740) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 8707754990291166740488) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135039063399366860) (lf 101162049568824) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3506553)) (node (node (lf 3825524773) (lf 134155384815652) (lf 3825524773) (lf 3825524773)) (node (lf 131405532684431) (lf 972888576092618764) (lf 131405532684431) (lf 131405532684431)) (lf 16577781975) (lf 117658213859356))) (node (node (node (lf 9597689991) (lf 131953475846196) (lf 9597689991) (lf 9597689991)) (node (lf 64325524299797) (lf 1062972121162809418) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 972870983906312228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067521)) (node (node (lf 12013723795) (lf 131956025983066) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 74770817515528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 9002839861568947552294) (lf 7047274567) (lf 7047274567)) (lf 3293511)) (node (node (lf 120957017759898) (lf 1004393986301149204) (lf 120957017759898) (lf 120957017759898)) (node (lf 48933166964745) (lf 1098953083654569992) (lf 48933166964745) (lf 48933166964745)) (node (lf 13577380161132323242088) (lf 9002983986652628320312) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 105562780467216)) (node (node (lf 129205167022219) (lf 1062954526560845862) (lf 129205167022219) (lf 129205167022219)) (node (lf 1513271052682756168) (lf 81367887282196) (lf 1513271052682756168) (lf 1513271052682756168)) (lf 1153058410315284696) (lf 1474612))) (node (node (node (lf 79174032212100) (lf 119859250413626) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107957911) (lf 1004423677678944344) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869901) (lf 101162049536036) (lf 6241869901) (lf 6241869901)) (lf 3285391)) (node (node (lf 98966516703378) (lf 891787499385962504) (lf 98966516703378) (lf 98966516703378)) (node (lf 516151) (lf 8707610875103090622472) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 1062940778773151782) (lf 7315742795) (lf 7315742795)) (lf 3391829)) (node (node (lf 1269903) (lf 81370840555540) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 115454224138252) (lf 120410416455883) (lf 120410416455883)) (node (lf 16309182643) (lf 120953259130940) (lf 16309182643) (lf 16309182643)) (lf 7896134284241535614992)) (node (node (lf 8781505959233624260750) (lf 97863514972210) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119861130453138) (lf 765693307493105684) (lf 119861130453138) (lf 119861130453138)) (lf 16846250171) (lf 109964048269376))) (node (node (node (lf 42333143965709) (lf 8855355999663247949896) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362543159) (lf 129757338239080) (lf 4362543159) (lf 4362543159)) (node (lf 1135028616763637916) (lf 945866977925742628) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3522845)) (node (node (lf 5973155861) (lf 81370235961356) (lf 5973155861) (lf 5973155861)) (node (lf 15369576581) (lf 7453313342881852227592) (lf 15369576581) (lf 15369576581)) (node (lf 13429734148749317144652) (lf 828760194950823986) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3228009)) (node (node (lf 105563922071696) (lf 111057050353700) (lf 105563922071696) (lf 105563922071696)) (node (lf 7315497035) (lf 972875381952888844) (lf 7315497035) (lf 7315497035)) (node (lf 139104664461493) (lf 990910672257384536) (lf 139104664461493) (lf 139104664461493)) (lf 138548935098396)) (node (node (lf 11289920815357227335731) (lf 118760074313788) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 48934106587207) (lf 909808493555843092) (lf 48934106587207) (lf 48934106587207)) (lf 141304224653533) (lf 136353133035596))))) (node (node (node (node (node (lf 90117) (lf 1785946) (lf 90117) (lf 90117)) (node (lf 133602945179827) (lf 129757338239036) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748119) (lf 9002902902068126203924) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609606910172)) (node (node (lf 9887797112474236461060) (lf 119860189937736) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4362543157) (lf 666607512983797768) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 972892974139195428) (lf 778319) (lf 778319)) (lf 3227941)) (node (node (lf 10330573028833030733832) (lf 91265840758796) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 15302459524) (lf 8707691939896383438856) (lf 15302459524) (lf 15302459524)) (node (lf 132507057873101) (lf 97863514685490) (lf 132507057873101) (lf 132507057873101)) (lf 3309933)) (node (node (lf 30239724199943) (lf 118753631862820) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315496973) (lf 972878680487821324) (lf 7315496973) (lf 7315496973)) (node (lf 1135041812513980596) (lf 1099008059235991656) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 102265050841116))) (node (node (node (lf 2483101701) (lf 9297996781644673400884) (lf 2483101701) (lf 2483101701)) (node (lf 29140480991253) (lf 1099000917913403462) (lf 29140480991253) (lf 29140480991253)) (node (lf 991321) (lf 828753594659684388) (lf 991321) (lf 991321)) (lf 2056415)) (node (node (lf 9731956873) (lf 8855401038958056620110) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 666607515668217864) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 765703203097755686) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 33537050976269) (lf 12818645004) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 9002920909869565952008) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 8707755016679445807160) (lf 16175194319) (lf 16175194319)) (lf 3416479)) (node (node (lf 7046750217) (lf 891817740720455718) (lf 7046750217) (lf 7046750217)) (node (lf 8781650092016033906830) (lf 990910671452045324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528306077785) (lf 9298239962830412316700))) (node (node (node (lf 13355835527) (lf 109963377180726) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025301) (lf 1004421478253002834) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733373595) (lf 972875381952888868) (lf 121510733373595) (lf 121510733373595)) (lf 17249050865)) (node (node (lf 7748434236364146507923) (lf 105015709261880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860085) (lf 74773770305544) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 1098969576328626214) (lf 16577781959) (lf 16577781959)) (lf 3293515)) (node (node (lf 221207) (lf 891794096455729172) (lf 221207) (lf 221207)) (node (lf 57730333745161) (lf 81367887151116) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852679251) (lf 1098979471933636664) (lf 7852679251) (lf 7852679251)) (lf 136349106503696)) (node (node (lf 1053944579064422538) (lf 122606955495466) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1513271052548505616) (lf 990873288056274964) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 1153058410180837560) (lf 109963377180726))) (node (node (node (lf 109960827576452) (lf 109964048269376) (lf 109960827576452) (lf 109960827576452)) (node (lf 135801968418983) (lf 1062972122102333528) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241755165) (lf 115454224334884) (lf 6241755165) (lf 6241755165)) (lf 3244301)) (node (node (lf 450583) (lf 1004418174752014344) (lf 450583) (lf 450583)) (node (lf 1564847) (lf 7969759126551875895304) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 828755796904312874) (lf 15906726091) (lf 15906726091)) (lf 3178845)) (node (node (lf 1826967) (lf 1099000914557960212) (lf 1826967) (lf 1826967)) (node (lf 129206375243915) (lf 134148203511820) (lf 129206375243915) (lf 129206375243915)) (node (lf 8389599349) (lf 1099008059235991612) (lf 8389599349) (lf 8389599349)) (lf 119856431841296)) (node (node (lf 12886327440) (lf 122607895019576) (lf 12886327440) (lf 12886327440)) (node (lf 7852466259) (lf 801722104512135188) (lf 7852466259) (lf 7852466259)) (lf 68727329366077) (lf 131954281152576)))) (node (node (node (node (lf 155659) (lf 2064508) (lf 155659) (lf 155659)) (node (lf 1089973376620331187) (lf 1004413780866187334) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 135804116164807) (lf 9002956945263654748180) (lf 135804116164807) (lf 135804116164807)) (lf 1056863)) (node (node (lf 9731956875) (lf 113263388508236) (lf 9731956875) (lf 9731956875)) (node (lf 532537) (lf 74770817318920) (lf 532537) (lf 532537)) (node (lf 876645) (lf 990910671452045348) (lf 876645) (lf 876645)) (lf 3162411)) (node (node (lf 10537361555) (lf 14965768204) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504854519879) (lf 945830694041911304) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 139104396091597) (lf 7969939293626715226162) (lf 139104396091597) (lf 139104396091597)) (lf 3539313)) (node (node (lf 127005338427527) (lf 12818645028) (lf 127005338427527) (lf 127005338427527)) (node (lf 130306960629963) (lf 108856349261836) (lf 130306960629963) (lf 130306960629963)) (lf 7986667575) (lf 8855301932278463594524))) (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (node (lf 33538930286613) (lf 972888576562495562) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564376776) (lf 972868784883023908) (lf 14564376776) (lf 14564376776)) (lf 2023615)) (node (node (lf 3422724115) (lf 136353267253326) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 666607518621007880) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 7305739406784581795878) (lf 7852630117) (lf 7852630117)) (lf 3440961)) (node (node (lf 85837127537679366701088780) (lf 129757338238988) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575462789254) (lf 8707809033486695284744) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911055) (lf 8707773031077955321912) (lf 16040911055) (lf 16040911055)) (lf 85771570872336)) (node (node (lf 7046897673) (lf 945860936248999974) (lf 7046897673) (lf 7046897673)) (node (lf 7583948873) (lf 1062970465587003404) (lf 7583948873) (lf 7583948873)) (lf 136905775554777) (lf 1425454))) (node (node (node (lf 7305658333200028598407) (lf 131953610063926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098979476296319124) (lf 122609640210514) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407790235) (lf 1098976173398310948) (lf 138003407790235) (lf 138003407790235)) (lf 17248952513)) (node (node (lf 172037) (lf 1004384089891045384) (lf 172037) (lf 172037)) (node (lf 68723839311901) (lf 6789149491433807593480) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584161895) (lf 7969939287029645459494) (lf 7584161895) (lf 7584161895)) (lf 3244369)) (node (node (lf 86441664369572614215221262) (lf 945837291984273428) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564270217) (lf 990873288056143884) (lf 14564270217) (lf 14564270217)) (node (lf 16846332147) (lf 111057654333500) (lf 16846332147) (lf 16846332147)) (lf 102264245534736)) (node (node (lf 11745452199) (lf 1062972119015325738) (lf 11745452199) (lf 11745452199)) (node (lf 7718199315) (lf 6272640663966070390804) (lf 7718199315) (lf 7718199315)) (lf 16980599027) (lf 136351656640566))) (node (node (node (lf 5033517067) (lf 117660629778496) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651925158) (lf 120953259155548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733389981) (lf 129749620326436) (lf 121510733389981) (lf 121510733389981)) (lf 3375385)) (node (node (lf 14429642899) (lf 1004423672310235144) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 801715504489578504) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250187) (lf 945849387216158762) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 270365) (lf 122607492284452) (lf 270365) (lf 270365)) (node (lf 1053962173398221003) (lf 909818389160312844) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 112434676557187077582389300) (lf 8117540281008563880010) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 98966515908636)) (node (node (lf 131954281660560) (lf 1004421476508172344) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852417045) (lf 7305739396888977145876) (lf 7852417045) (lf 7852417045)) (lf 114852675792889672658419772) (lf 1638472)))) (node (node (node (node (lf 1204357) (lf 109962840309806) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 1004421477447696454) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 9002983966861419020308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 115457138689183988937637950)) (node (node (lf 11745222795) (lf 8855401037858544992332) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719541) (lf 74773770108936) (lf 106115288719541) (lf 106115288719541)) (node (lf 1594336947366314084) (lf 120953259130916) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3457327)) (node (node (lf 12550627475) (lf 122609103093772) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504854511622) (lf 1062924286098374664) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1080994218402152652) (lf 9003074055346641010738) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3408249)) (node (node (lf 126455515504774) (lf 129757338239012) (lf 126455515504774) (lf 126455515504774)) (node (lf 5302214727) (lf 129749620326412) (lf 5302214727) (lf 5302214727)) (lf 16712130743) (lf 109961632350236))) (node (node (node (lf 2617319431) (lf 9298086853637220974644) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 111057654505546) (lf 64325255864341) (lf 64325255864341)) (node (lf 16644776136) (lf 1098969576328445988) (lf 16644776136) (lf 16644776136)) (lf 2105473)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078634) (lf 765686706262540296) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1941733) (lf 8117396146029278461990) (lf 1941733) (lf 1941733)) (lf 3162439)) (node (node (lf 87971467575444) (lf 81370236092436) (lf 87971467575444) (lf 87971467575444)) (node (lf 7047028807) (lf 990866691792273416) (lf 7047028807) (lf 7047028807)) (node (lf 1974385) (lf 8117540271112959230008) (lf 1974385) (lf 1974385)) (lf 85771570872336)) (node (node (lf 102816082649227) (lf 990896932522786854) (lf 102816082649227) (lf 102816082649227)) (node (lf 5167980561) (lf 747678904554389524) (lf 5167980561) (lf 5167980561)) (lf 141303956283577) (lf 112162266251316))) (node (node (node (lf 598025) (lf 109963645616186) (lf 598025) (lf 598025)) (node (lf 31339772796967) (lf 1099000918718709842) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 945857082320945188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195139)) (node (node (lf 99516339626117) (lf 1004393985495842824) (lf 99516339626117) (lf 99516339626117)) (node (lf 11658900736126696718364) (lf 7969741112153366380552) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8121032777) (lf 8707836071577133973542) (lf 8121032777) (lf 8121032777)) (lf 3162451)) (node (node (lf 1564833) (lf 1004421474092253204) (lf 1564833) (lf 1564833)) (node (lf 12175328513094859710474) (lf 101158828146700) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16577880243) (lf 118754235842620) (lf 16577880243) (lf 16577880243)) (lf 109960827043856)) (node (node (lf 16040452263) (lf 1004413779524010034) (lf 16040452263) (lf 16040452263)) (node (lf 120410953375891) (lf 7969741118750436147220) (lf 120410953375891) (lf 120410953375891)) (lf 16846315739) (lf 1523770))) (node (node (node (lf 13624369291) (lf 9298239982621621616704) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 1098999263142862940) (lf 1515577) (lf 1515577)) (node (lf 121510666272924) (lf 108858631045156) (lf 121510666272924) (lf 121510666272924)) (lf 3375389)) (node (node (lf 963870385950048390) (lf 1062972116733624328) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231119008) (lf 9002812823478508863496) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1941613) (lf 828760191998033970) (lf 1941613) (lf 1941613)) (lf 3342691)) (node (node (lf 10805813393) (lf 14965768228) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212746) (lf 1098969576328445964) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104933028069) (lf 9003002015344788996178) (lf 139104933028069) (lf 139104933028069)) (lf 1277980)) (node (node (lf 32439150206995) (lf 1062972119954849848) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852498965) (lf 8707691946493453205524) (lf 7852498965) (lf 7852498965)) (lf 139105067180253) (lf 117661435084876)))) (node (node (node (node (lf 80273610948740) (lf 100067638165556) (lf 80273610948740) (lf 80273610948740)) (node (lf 64325255864371) (lf 122608834904134) (lf 64325255864371) (lf 64325255864371)) (node (lf 729175) (lf 1098959680724336660) (lf 729175) (lf 729175)) (lf 2105567)) (node (node (lf 13892968591) (lf 136353133035596) (lf 13892968591) (lf 13892968591)) (node (lf 105565532897460) (lf 6124985639985762959368) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925351) (lf 134148204068900) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 14698373275) (lf 118753631862796) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 9002902895471056437256) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584210991) (lf 1062950674377441336) (lf 7584210991) (lf 7584210991)) (lf 3539321)) (node (node (lf 2617548809) (lf 860280998456541222) (lf 2617548809) (lf 2617548809)) (node (lf 1071978770998051014) (lf 990902974870536204) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577781943) (lf 119857237147676))) (node (node (node (lf 10134560903) (lf 136351522422836) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 1098989367538212938) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 93465468026916) (lf 121510733439179) (lf 121510733439179)) (lf 8658034801)) (node (node (lf 14161207443) (lf 136354072559706) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026805) (lf 909801896485879816) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274535) (lf 972868784883204134) (lf 7047274535) (lf 7047274535)) (lf 3342663)) (node (node (lf 120956816408724) (lf 1004396185324437524) (lf 120956816408724) (lf 120956816408724)) (node (lf 57729259986953) (lf 9003074032256896827400) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194349) (lf 990893080071340088) (lf 16175194349) (lf 16175194349)) (lf 109960827043856)) (node (node (lf 102266259726474) (lf 1062972118746890278) (lf 102266259726474) (lf 102266259726474)) (node (lf 1513252360850833424) (lf 891794094777729044) (lf 1513252360850833424) (lf 1513252360850833424)) (lf 1153058410315284664) (lf 131953475846196))) (node (node (node (lf 900799099506311300) (lf 131953878499386) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802102669491) (lf 118754235899992) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369947) (lf 1062950674377408548) (lf 8389369947) (lf 8389369947)) (lf 3318163)) (node (node (lf 98966046916740) (lf 1004411577682149384) (lf 98966046916740) (lf 98966046916740)) (node (lf 516143) (lf 9002758780282980319240) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 1098969576328986662) (lf 7315742763) (lf 7315742763)) (lf 3359063)) (node (node (lf 1564827) (lf 122605479460884) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 118753161674764) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224480056519836713138) (lf 1062970465587003452) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 8043708236831480463376)) (node (node (lf 12953444497) (lf 1062947375842844722) (lf 12953444497) (lf 12953444497)) (node (lf 133055269986450) (lf 6789203541226405904404) (lf 133055269986450) (lf 133055269986450)) (lf 16846119099) (lf 112163071557696))) (node (node (node (lf 9887580933094851559428) (lf 8043708267617806041160) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524816023607) (lf 134148204068959) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297830044) (lf 972888576092618788) (lf 138553297830044) (lf 138553297830044)) (lf 3359007)) (node (node (lf 10330428900450144256008) (lf 122605478772748) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 15369609349) (lf 7748461248061741924360) (lf 15369609349) (lf 15369609349)) (node (lf 13429788193594314408012) (lf 8707691962986127622194) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3309929)) (node (node (lf 3557072901) (lf 122609103093796) (lf 3557072901) (lf 3557072901)) (node (lf 5167996941) (lf 97863514603532) (lf 5167996941) (lf 5167996941)) (node (lf 1135043461982863588) (lf 9003002018643323879512) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 6641611578635998052380)) (node (node (lf 11289920813158069854226) (lf 12818645052) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 103367511432038939215151126) (lf 972858889278554132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664527069) (lf 1687630))))) (node (node (node (node (node (lf 155653) (lf 136354072559706) (lf 155653) (lf 155653)) (node (lf 133603213615283) (lf 134148203995196) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415303) (lf 7969939277134040809492) (lf 135804250415303) (lf 135804250415303)) (lf 1139548161054703836)) (node (node (lf 1171471) (lf 131954818023496) (lf 1171471) (lf 1171471)) (node (lf 466997) (lf 74769206706184) (lf 466997) (lf 466997)) (node (lf 1827035) (lf 990907372917112868) (lf 1827035) (lf 1827035)) (lf 3260709)) (node (node (lf 3959660571) (lf 122606686879756) (lf 3959660571) (lf 3959660571)) (node (lf 15302492292) (lf 9002839845076273135624) (lf 15302492292) (lf 15302492292)) (node (lf 139104127639757) (lf 1098976173398392882) (lf 139104127639757) (lf 139104127639757)) (lf 3342701)) (node (node (lf 56628540203047) (lf 122610042732580) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468941) (lf 990893079265738764) (lf 59929625468941) (lf 59929625468941)) (lf 1135043461982748852) (lf 8855274910680699322396))) (node (node (node (lf 1409392645) (lf 7379562419573154644020) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412517) (lf 945866978798223434) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901705) (lf 91263491948580) (lf 8120901705) (lf 8120901705)) (lf 2056383)) (node (node (lf 10805715081) (lf 119860592590926) (lf 10805715081) (lf 10805715081)) (node (lf 33539064487979) (lf 7748299118475156291592) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 6789203551122010554406) (lf 7315726437) (lf 7315726437)) (lf 3277117)) (node (node (lf 51129237020685) (lf 6980100108) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865450695) (lf 7969939270536971042824) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16175194287) (lf 9002902921859335503928) (lf 16175194287) (lf 16175194287)) (lf 3539325)) (node (node (lf 3825508361) (lf 1004411579695415334) (lf 3825508361) (lf 3825508361)) (node (lf 5302231113) (lf 118754235842572) (lf 5302231113) (lf 5302231113)) (lf 66528306077753) (lf 9298275991627431346204))) (node (node (node (lf 11208417415) (lf 112162400469046) (lf 11208417415) (lf 11208417415)) (node (lf 101167217918100) (lf 990907373118521426) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003407855819) (lf 990889780730806308) (lf 138003407855819) (lf 138003407855819)) (lf 17249050817)) (node (node (lf 1220629) (lf 74773166129160) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 1062924286098178056) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 7969885243834116915238) (lf 16577781927) (lf 16577781927)) (lf 3342667)) (node (node (lf 778267) (lf 1004411578487455764) (lf 778267) (lf 778267)) (node (lf 14564270279) (lf 891794094777597964) (lf 14564270279) (lf 14564270279)) (node (lf 7852679219) (lf 972886377069330492) (lf 7852679219) (lf 7852679219)) (lf 138548129792016)) (node (node (lf 1433647) (lf 972882534281707562) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 81370840072212) (lf 1728595) (lf 1728595)) (lf 2056315) (lf 113261912113206))) (node (node (node (lf 1138699) (lf 9150485886046581620800) (lf 1138699) (lf 1138699)) (node (lf 135801968418967) (lf 1098997069152944216) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369885) (lf 118753161871396) (lf 8389369885) (lf 8389369885)) (lf 3260685)) (node (node (lf 712727) (lf 972852292678778888) (lf 712727) (lf 712727)) (node (lf 1581121) (lf 8117333079141820743688) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 8707691958588081111082) (lf 15906726059) (lf 15906726059)) (lf 3277149)) (node (node (lf 1564815) (lf 105014500835364) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 828753594659684364) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867061) (lf 8117540278809540624454) (lf 68727597867061) (lf 68727597867061)) (lf 131951059927056)) (node (node (lf 16107700398) (lf 891813887665029176) (lf 16107700398) (lf 16107700398)) (node (lf 5973368853) (lf 8707664924895688933396) (lf 5973368853) (lf 5973368853)) (lf 68727329235005) (lf 136352327729216)))) (node (node (node (node (lf 1161938600137375748) (lf 136355548954736) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1089971177462849682) (lf 945864779774967878) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798002144061571270) (lf 8117540251321749930004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007711)) (node (node (lf 9731956871) (lf 8855365009061525962828) (lf 9731956871) (lf 9731956871)) (node (lf 8120705081) (lf 945830694041518088) (lf 8120705081) (lf 8120705081)) (node (lf 876647) (lf 118754235842596) (lf 876647) (lf 876647)) (lf 3244331)) (node (node (lf 10537361547) (lf 108858027065356) (lf 10537361547) (lf 10537361547)) (node (lf 12027664488512367419398) (lf 972852292208787464) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139104127590605) (lf 9002983983354093436978) (lf 139104127590605) (lf 139104127590605)) (lf 3277173)) (node (node (lf 127005875298439) (lf 6980100132) (lf 127005875298439) (lf 127005875298439)) (node (lf 15906611405) (lf 111055640952844) (lf 15906611405) (lf 15906611405)) (lf 16712130803) (lf 9150449837458353291292))) (node (node (node (lf 1122437) (lf 8855337974269622157364) (lf 1122437) (lf 1122437)) (node (lf 64325524332597) (lf 1004421477716131914) (lf 64325524332597) (lf 64325524332597)) (node (lf 16644776150) (lf 990883183660941348) (lf 16644776150) (lf 16644776150)) (lf 1958111)) (node (node (lf 5570207763) (lf 138552290541646) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 8707529810309797806088) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 7453313359374526644262) (lf 7315693605) (lf 7315693605)) (lf 3506497)) (node (node (lf 85837127663781805736280084) (lf 134148203995148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575865442438) (lf 8117540244724680163336) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911023) (lf 9002920936257845018680) (lf 16040911023) (lf 16040911023)) (lf 6641530507245635469328)) (node (node (lf 1400875) (lf 1004418176765280294) (lf 1400875) (lf 1400875)) (node (lf 5302198289) (lf 1098999263142838284) (lf 5302198289) (lf 5302198289)) (lf 136905775554745) (lf 100067638165556))) (node (node (node (lf 1122313) (lf 105565599039546) (lf 1122313) (lf 1122313)) (node (lf 134152566751380) (lf 1062964968028889170) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029675210) (lf 101159096746020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1157563659344281792)) (node (node (lf 434197) (lf 74773166325768) (lf 434197) (lf 434197)) (node (lf 68723570810909) (lf 747672308961034248) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274569) (lf 945847188192903206) (lf 7047274569) (lf 7047274569)) (lf 3260753)) (node (node (lf 1319067) (lf 1004418175557320724) (lf 1319067) (lf 1319067)) (node (lf 118760746303624) (lf 81370839941132) (lf 118760746303624) (lf 118760746303624)) (node (lf 16443662547) (lf 972892974139195452) (lf 16443662547) (lf 16443662547)) (lf 105562780467216)) (node (node (lf 11745452175) (lf 1098971775352168490) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 6567788569145960087572) (lf 63228026216531) (lf 63228026216531)) (lf 16980599019) (lf 138550679928886))) (node (node (node (lf 11476787339) (lf 119859653066816) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 122610311299164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 134148203708452) (lf 139103053766813) (lf 139103053766813)) (lf 3408153)) (node (node (lf 12282159239) (lf 74773770788872) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 7969795155348894924808) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250155) (lf 8117540263416377835562) (lf 16846250155) (lf 16846250155)) (lf 3162467)) (node (node (lf 270353) (lf 105015708942372) (lf 270353) (lf 270353)) (node (lf 981897982156300426) (lf 972868784883023884) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104933028083) (lf 972888577166475338) (lf 139104933028083) (lf 139104933028083)) (lf 105563585773596)) (node (node (lf 16107700368) (lf 105015709335608) (lf 16107700368) (lf 16107700368)) (node (lf 7852499033) (lf 7969822183543728963604) (lf 7852499033) (lf 7852499033)) (lf 114852675792889672658288700) (lf 131954818023496)))) (node (node (node (node (lf 1138823) (lf 119858445107246) (lf 1138823) (lf 1138823)) (node (lf 33538930286643) (lf 990900776048754758) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 990873288862040084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105595)) (node (node (lf 13892706443) (lf 119860458373196) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297269) (lf 1062924286097981448) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892581) (lf 1062970465587003428) (lf 1892581) (lf 1892581)) (lf 3162419)) (node (node (lf 14698111123) (lf 115455096930316) (lf 14698111123) (lf 14698111123)) (node (lf 118211393167559) (lf 1098953083654209544) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416012) (lf 972878680487854136) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3424633)) (node (node (lf 126456052375686) (lf 134153237332004) (lf 126456052375686) (lf 126456052375686)) (node (lf 131405532717255) (lf 972886377069330444) (lf 131405532717255) (lf 131405532717255)) (lf 16577880279) (lf 112160655638556))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (node (lf 33538661720085) (lf 122609103339594) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 828755793682972708) (lf 1794139) (lf 1794139)) (lf 8658067577)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 801715503818375176) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2007269) (lf 828753597881057318) (lf 2007269) (lf 2007269)) (lf 3211591)) (node (node (lf 990879889489084564) (lf 122605478903828) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4899528713) (lf 8707854069482969071624) (lf 4899528713) (lf 4899528713)) (node (lf 7584194665) (lf 972878681561825336) (lf 7584194665) (lf 7584194665)) (lf 98965710602256)) (node (node (lf 129205167055019) (lf 105014501376038) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583932433) (lf 801722100888141844) (lf 7583932433) (lf 7583932433)) (lf 136905641107641) (lf 117659824472116))) (node (node (node (lf 110510650499207) (lf 112162668904506) (lf 110510650499207) (lf 110510650499207)) (node (lf 93696104730989123407757334) (lf 990910678095855704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 972878680487821348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3219847)) (node (node (lf 810733704834072708) (lf 74773166522376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532543) (lf 8117315064743311228936) (lf 532543) (lf 532543)) (node (lf 108807751488355205487820872) (lf 9002983976757023670310) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227987)) (node (node (lf 1826977) (lf 990873288258060308) (lf 1826977) (lf 1826977)) (node (lf 12175328519691929477130) (lf 4026826764) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16846315731) (lf 1062968266563715132) (lf 16846315731) (lf 16846315731)) (lf 7600977371862391160848)) (node (node (lf 16040452239) (lf 972882534818578482) (lf 16040452239) (lf 16040452239)) (node (lf 133605092909203) (lf 747678908983590932) (lf 133605092909203) (lf 133605092909203)) (lf 16846315707) (lf 131953878499386))) (node (node (node (lf 13624500363) (lf 9298276011418640646208) (lf 13624500363) (lf 13624500363)) (node (lf 3825655861) (lf 1099000919389798492) (lf 3825655861) (lf 3825655861)) (node (lf 138553297944732) (lf 1062958370958917668) (lf 138553297944732) (lf 138553297944732)) (lf 3440925)) (node (node (lf 3825377289) (lf 1098953083654496264) (lf 3825377289) (lf 3825377289)) (node (lf 15369609417) (lf 828737102253850632) (lf 15369609417) (lf 15369609417)) (node (lf 68727060930637) (lf 7453313365971596410930) (lf 68727060930637) (lf 68727060930637)) (lf 3178857)) (node (node (lf 12953329821) (lf 108858027065380) (lf 12953329821) (lf 12953329821)) (node (lf 1679437) (lf 972870983906312204) (lf 1679437) (lf 1679437)) (node (lf 139104933028021) (lf 1062964968028962898) (lf 139104933028021) (lf 139104933028021)) (lf 131951865233436)) (node (node (lf 63225878454323) (lf 122609103093820) (lf 63225878454323) (lf 63225878454323)) (node (lf 1531287651155116052) (lf 9002839851673342902292) (lf 1531287651155116052) (lf 1531287651155116052)) (lf 141304224719085) (lf 1671244)))) (node (node (node (node (lf 1089541) (lf 9150404814656219037748) (lf 1089541) (lf 1089541)) (node (lf 33538661834789) (lf 1062958370959122502) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401673) (lf 9003074038853966594068) (lf 5973401673) (lf 5973401673)) (lf 2105535)) (node (node (lf 7600842263877932630150) (lf 138552156323916) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136351858475188) (lf 6272559592575707807752) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 1099008059235991588) (lf 1990887) (lf 1990887)) (lf 3473719)) (node (node (lf 8043618171440365453450) (lf 122610042732556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 7969903241739952013320) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449731119) (lf 1098979471933276216) (lf 7449731119) (lf 7449731119)) (lf 3187075)) (node (node (lf 7046750245) (lf 860285396503117862) (lf 7046750245) (lf 7046750245)) (node (lf 999912930287337614) (lf 111057654333452) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577650871) (lf 131951865233436))) (node (node (node (lf 11208302727) (lf 138550545711156) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740181) (lf 1099000918181838922) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139091) (lf 828760191729549348) (lf 138003542139091) (lf 138003542139091)) (lf 8658034753)) (node (node (lf 12013756563) (lf 138553095848026) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 945830694041714696) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 990883183661121574) (lf 6912794663) (lf 6912794663)) (lf 3162443)) (node (node (lf 120957017759892) (lf 1004400583371014164) (lf 120957017759892) (lf 120957017759892)) (node (lf 7047159881) (lf 81366276538380) (lf 7047159881) (lf 7047159881)) (node (lf 17248952557) (lf 8707854095871248138296) (lf 17248952557) (lf 17248952557)) (lf 112159850332176)) (node (node (lf 128655344124075) (lf 1098983323579875366) (lf 128655344124075) (lf 128655344124075)) (node (lf 12396716463577138528272) (lf 909808493555646484) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 9445854497302812229816) (lf 138550545711156))) (node (node (node (lf 900799099506311300) (lf 138550948364346) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107859607) (lf 122610042863704) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 1098979471933243428) (lf 6241869853) (lf 6241869853)) (lf 3326211)) (node (node (lf 810733704834072708) (lf 909801897895477256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581247) (lf 6789167505832317108232) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 9002812842170206535722) (lf 7181262891) (lf 7181262891)) (lf 3408215)) (node (node (lf 1826971) (lf 1062930883168428052) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 120952453365772) (lf 113813212455051) (lf 113813212455051)) (node (lf 2007157) (lf 1098999263142838332) (lf 2007157) (lf 2007157)) (lf 113259361976336)) (node (node (lf 16174817455) (lf 1062972119552196658) (lf 16174817455) (lf 16174817455)) (node (lf 133055538421906) (lf 801722101559345172) (lf 133055538421906) (lf 133055538421906)) (lf 9298289549712696230074) (lf 117660629778496))) (node (node (node (lf 9887797105876965343236) (lf 113263120072776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 466999) (lf 134155384815720) (lf 466999) (lf 466999)) (node (lf 1826911) (lf 990902974870536228) (lf 1826911) (lf 1826911)) (lf 3440927)) (node (node (lf 10330573028833030750228) (lf 6375637004) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 15302492360) (lf 7969822176946659196936) (lf 15302492360) (lf 15302492360)) (node (lf 13429788191944845590604) (lf 9002839868166017318962) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178861)) (node (node (lf 1315106070263537668) (lf 115455096930340) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 59928551710733) (lf 1098976173398310924) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298276040563618513076) (lf 1062968266563846232) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 6715425576528734748700)) (node (node (lf 11289920815357093109778) (lf 6980100156) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 103367511432038939215052822) (lf 81370840268820) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445872513900345131228) (lf 1753174))))) (node (node (node (node (node (lf 90119) (lf 1966192) (lf 90119) (lf 90119)) (node (lf 102816619585683) (lf 134155384815676) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 8117513229723985657876) (lf 119311441649815) (lf 119311441649815)) (lf 1153060609204256988)) (node (node (lf 3154255887) (lf 136352864600136) (lf 3154255887) (lf 3154255887)) (node (lf 8120639541) (lf 747672307484426248) (lf 8120639541) (lf 8120639541)) (node (lf 1827031) (lf 115455700910116) (lf 1827031) (lf 1827031)) (lf 3309861)) (node (node (lf 6107144219) (lf 93464864047116) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 891787497708158984) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 9002902918560800620594) (lf 139104396091621) (lf 139104396091621)) (lf 3285391)) (node (node (lf 100617059360903) (lf 120952655151140) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832738507) (lf 101162049536012) (lf 14832738507) (lf 14832738507)) (lf 8121147479) (lf 9150422815860589019164))) (node (node (node (lf 2483134469) (lf 105565196386356) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412501) (lf 1004418179181199434) (lf 64324987412501) (lf 64324987412501)) (node (lf 136903762043081) (lf 891803990382395428) (lf 136903762043081) (lf 136903762043081)) (lf 2023663)) (node (node (lf 87970662170760) (lf 8855419053356566134862) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550665754) (lf 7969660047360073564168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 9002812839971183280166) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 51131384569877) (lf 14966128652) (lf 51131384569877) (lf 51131384569877)) (node (lf 963883583378350214) (lf 8117513223126915891208) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16040943823) (lf 7969903268128231079992) (lf 16040943823) (lf 16040943823)) (lf 3383707)) (node (node (lf 7046897701) (lf 909832139229970470) (lf 7046897701) (lf 7046897701)) (node (lf 7583948877) (lf 1062968266563715084) (lf 7583948877) (lf 7583948877)) (lf 113643749955258445950812216) (lf 102266258800686))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (node (lf 134152768102578) (lf 1004423677276291154) (lf 134152768102578) (lf 134152768102578)) (node (lf 120410684874907) (lf 97863514603556) (lf 120410684874907) (lf 120410684874907)) (lf 17249018097)) (node (node (lf 172051) (lf 122604673400840) (lf 172051) (lf 172051)) (node (lf 35738221977629) (lf 1098953083654012936) (lf 35738221977629) (lf 35738221977629)) (node (lf 15503777959) (lf 7969903258232626429990) (lf 15503777959) (lf 15503777959)) (lf 3178833)) (node (node (lf 188431) (lf 909808494965243924) (lf 188431) (lf 188431)) (node (lf 13490512009) (lf 945837291111350284) (lf 13490512009) (lf 13490512009)) (node (lf 7718199347) (lf 108858631045180) (lf 7718199347) (lf 7718199347)) (lf 7379508356586416799760)) (node (node (lf 11142328850567594852366) (lf 1004421475568648234) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6107619411) (lf 1062930883167944724) (lf 6107619411) (lf 6107619411)) (lf 8389615675) (lf 117659958689846))) (node (node (node (lf 2885787659) (lf 112163071557696) (lf 2885787659) (lf 2885787659)) (node (lf 135801968320663) (lf 1098997064119607384) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492372788972978204) (lf 120952453562404) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3293453)) (node (node (lf 5838921751) (lf 1004421473286946824) (lf 5838921751) (lf 5838921751)) (node (lf 11806208975238779568160) (lf 765686710423339016) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 93465468174378) (lf 16040943819) (lf 16040943819)) (lf 3342685)) (node (node (lf 1826959) (lf 122606686879780) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 91263491948556) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121131061) (lf 972886378143219782) (lf 8121131061) (lf 8121131061)) (lf 136349106503696)) (node (node (lf 16107552912) (lf 1004413779926663224) (lf 16107552912) (lf 16107552912)) (node (lf 7852499027) (lf 9002812830075578630164) (lf 7852499027) (lf 7852499027)) (lf 68726792364093) (lf 138551351017536)))) (node (node (node (node (lf 1106053) (lf 138555109113976) (lf 1106053) (lf 1106053)) (node (lf 1089973376486105234) (lf 1004418178912763974) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8191327264458147414166) (lf 972858890352525332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 974943)) (node (node (lf 11745239183) (lf 8043744298613848326220) (lf 11745239183) (lf 11745239183)) (node (lf 8120705081) (lf 972852292208394248) (lf 8120705081) (lf 8120705081)) (node (lf 942183) (lf 1062968266563715108) (lf 942183) (lf 942183)) (lf 3309867)) (node (node (lf 12550643867) (lf 122608834625548) (lf 12550643867) (lf 12550643867)) (node (lf 12027736546106405347334) (lf 990866690986704904) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9298240007368016167116) (lf 9003001997752602951730) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3252619)) (node (node (lf 100067236438150) (lf 14966128676) (lf 100067236438150) (lf 100067236438150)) (node (lf 129757137707210) (lf 118753161871372) (lf 129757137707210) (lf 129757137707210)) (lf 16712130791) (lf 7600959364060951412764))) (node (node (node (lf 1220741) (lf 112162266251316) (lf 1220741) (lf 1220741)) (node (lf 31339638464533) (lf 990902975072010314) (lf 31339638464533) (lf 31339638464533)) (node (lf 136354006221000) (lf 91266444738596) (lf 136354006221000) (lf 136354006221000)) (lf 1958079)) (node (node (lf 5570453523) (lf 9298239990318203011150) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 9002677715489687502856) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564517) (lf 7748461264554416341030) (lf 7852564517) (lf 7852564517)) (lf 3522881)) (node (node (lf 121506572230805) (lf 134155384815628) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 972852293282758664) (lf 1646665) (lf 1646665)) (node (lf 16040714415) (lf 7969939296925250109496) (lf 16040714415) (lf 16040714415)) (lf 7895909104260166680592)) (node (node (lf 1342130966160039946) (lf 972882534013272102) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 7583948817) (lf 129749620686860) (lf 7583948817) (lf 7583948817)) (lf 136905775325369) (lf 102266661453876))) (node (node (node (lf 139273) (lf 8855301948771138011194) (lf 139273) (lf 139273)) (node (lf 134152768102548) (lf 1062972121699680338) (lf 134152768102548) (lf 134152768102548)) (node (lf 8191345281055680184474) (lf 891813885987192868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162371)) (node (node (lf 3557007381) (lf 122604673597448) (lf 3557007381) (lf 3557007381)) (node (lf 11658630518499585720348) (lf 7453232278088559411208) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8121098345) (lf 8117540261217354580006) (lf 8121098345) (lf 8121098345)) (lf 3293521)) (node (node (lf 1319063) (lf 972882532805312532) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063703115) (lf 1062930883167813644) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16443662515) (lf 115455700910140) (lf 16443662515) (lf 16443662515)) (lf 7527172381168909221904)) (node (node (lf 16040452267) (lf 1004403883919212594) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668972421138) (lf 6789149498030877360148) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16980599003) (lf 105565599039546))) (node (node (node (lf 13624270987) (lf 131954281152576) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 1062970465587028060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053652125) (lf 909835981346619428) (lf 139103053652125) (lf 139103053652125)) (lf 3424537)) (node (node (lf 14429642887) (lf 122604674154504) (lf 14429642887) (lf 14429642887)) (node (lf 12953526433) (lf 8117369107938839773192) (lf 12953526433) (lf 12953526433)) (node (lf 15772246187) (lf 972870984980430890) (lf 15772246187) (lf 15772246187)) (lf 3195235)) (node (node (lf 532513) (lf 122607894986788) (lf 532513) (lf 532513)) (node (lf 1053955576194228362) (lf 91266444738572) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 136905641320629) (lf 8707836091368343273546) (lf 136905641320629) (lf 136905641320629)) (lf 109961632350236)) (node (node (lf 1466419) (lf 101162049855544) (lf 1466419) (lf 1466419)) (node (lf 6241853461) (lf 8117396136133673811988) (lf 6241853461) (lf 6241853461)) (lf 139105067245805) (lf 136352864600136)))) (node (node (node (node (lf 1204359) (lf 6863008549512073887796) (lf 1204359) (lf 1204359)) (node (lf 31339638579237) (lf 1004423676470984774) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 8707854076080038838292) (lf 1777753) (lf 1777753)) (lf 2105591)) (node (node (lf 11745222791) (lf 8855419052257054507084) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184567) (lf 1098953083653816328) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 1098999263142838308) (lf 1925349) (lf 1925349)) (lf 3227955)) (node (node (lf 12550627467) (lf 122609640030220) (lf 12550627467) (lf 12550627467)) (node (lf 127007486189767) (lf 7969885227341442498568) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135037413930598604) (lf 990893079265771576) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3449251)) (node (node (lf 1035927981531652230) (lf 134148203995172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813078204559) (lf 108858631045132) (lf 113813078204559) (lf 113813078204559)) (lf 16577880247) (lf 113260167282716))) (node (node (node (lf 4765048839) (lf 119858847760436) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299813) (lf 1062960569982378058) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398278219) (lf 93462515236900) (lf 51133398278219) (lf 51133398278219)) (lf 8658067569)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998013082) (lf 828737101985251336) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 8707691956389057855526) (lf 1892455) (lf 1892455)) (lf 3227975)) (node (node (lf 990879889489084564) (lf 860278798225293332) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57730333745223) (lf 1062924286098735112) (lf 57730333745223) (lf 57730333745223)) (node (lf 8657969261) (lf 8707836081472738623544) (lf 8657969261) (lf 8657969261)) (lf 102264245534736)) (node (node (lf 129204361715851) (lf 122606687420454) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583899665) (lf 828743699055018004) (lf 7583899665) (lf 7583899665)) (lf 141303956054201) (lf 119858847760436))) (node (node (node (lf 110510650499205) (lf 117660227125306) (lf 110510650499205) (lf 110510650499205)) (node (lf 101717107957927) (lf 990910671653404760) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 990893079265738788) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 85771907383428) (lf 122604673794056) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 747672311913824264) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 990883184466690086) (lf 1925227) (lf 1925227)) (lf 3277139)) (node (node (lf 1269911) (lf 1004423673115541524) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694858) (lf 108856349065228) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16846315699) (lf 1098997064119550012) (lf 16846315699) (lf 16846315699)) (lf 112159850332176)) (node (node (lf 96218744414351) (lf 972875382422962226) (lf 96218744414351) (lf 96218744414351)) (node (lf 133055538446547) (lf 9002758786880050085908) (lf 133055538446547) (lf 133055538446547)) (lf 16846250203) (lf 136351925076026))) (node (node (node (lf 909820593553129611) (lf 112163608428616) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3825655861) (lf 129749620686943) (lf 3825655861) (lf 3825655861)) (node (lf 1135028616763637916) (lf 1098987168514752548) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3490077)) (node (node (lf 5972860937) (lf 1099000913752653832) (lf 5972860937) (lf 5972860937)) (node (lf 13758963845) (lf 7305739390291907379208) (lf 13758963845) (lf 13758963845)) (node (lf 110016824881924623630630988) (lf 7969822200036403380274) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3211625)) (node (node (lf 12953329809) (lf 122608834625572) (lf 12953329809) (lf 12953329809)) (node (lf 6241755211) (lf 93465468026892) (lf 6241755211) (lf 6241755211)) (node (lf 136905641205941) (lf 1098993765584797778) (lf 136905641205941) (lf 136905641205941)) (lf 136349911810076)) (node (node (lf 32439284424723) (lf 122609640030268) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 891794094777925652) (lf 1761367) (lf 1761367)) (lf 141304224719069) (lf 131955086458956)))) (node (node (node (node (lf 872488965) (lf 9297978767246163886132) (lf 872488965) (lf 872488965)) (node (lf 33538661834773) (lf 1062972120894373958) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901719) (lf 765703198936973348) (lf 8120901719) (lf 8120901719)) (lf 2056439)) (node (node (lf 1187857) (lf 9298239989218691383372) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 6567707497755597504520) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990891) (lf 6789167522324991524902) (lf 1990891) (lf 1990891)) (lf 3522871)) (node (node (lf 1286173) (lf 120952655151116) (lf 1286173) (lf 1286173)) (node (lf 127007083520135) (lf 8117477194329896861704) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175194347) (lf 7969885253729721565240) (lf 16175194347) (lf 16175194347)) (lf 3219847)) (node (node (lf 3825524745) (lf 860288695038050342) (lf 3825524745) (lf 3825524745)) (node (lf 1071978770998050958) (lf 972892974139195404) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 9150697582724241866934) (lf 136349911810076))) (node (node (node (lf 13355786375) (lf 105565330604086) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025331) (lf 972892981051457618) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439131) (lf 97860561813540) (lf 121510733439131) (lf 121510733439131)) (lf 8657969217)) (node (node (lf 14161240211) (lf 136355548954736) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 972852292208590856) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 91266444918822) (lf 16040911047) (lf 16040911047)) (lf 3195211)) (node (node (lf 270359) (lf 1004403881905946644) (lf 270359) (lf 270359)) (node (lf 5973286921) (lf 747678904554258444) (lf 5973286921) (lf 5973286921)) (node (lf 140753663541484) (lf 9003002001051137835064) (lf 140753663541484) (lf 140753663541484)) (lf 117657408552976)) (node (node (lf 128654538793098) (lf 1098969576328912934) (lf 128654538793098) (lf 128654538793098)) (node (lf 1513271052682756112) (lf 945837291111481364) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 1121531563521802424) (lf 102266795671606))) (node (node (node (lf 109960357789828) (lf 9298239979323086733370) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 1062968272133914712) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 108856349261860) (lf 68725718605853) (lf 68725718605853)) (lf 3178765)) (node (node (lf 98966516703364) (lf 1004413776705437704) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564859) (lf 765686707470549000) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 7969822195638356869162) (lf 16040960235) (lf 16040960235)) (lf 3424599)) (node (node (lf 1237135) (lf 1062972117538930708) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 6979616780) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121131123) (lf 129749620686908) (lf 8121131123) (lf 8121131123)) (lf 8855364976076177129488)) (node (node (lf 16174669969) (lf 1098983324385181746) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970954113170) (lf 7305712375291212873748) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2072701) (lf 119859653066816))) (node (node (node (lf 9887797112474236461066) (lf 8855365006862502707272) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8120639543) (lf 1099008059235991647) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 111057654333476) (lf 778331) (lf 778331)) (lf 3178789)) (node (node (lf 10330573028832359645192) (lf 14965571596) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 13691846788) (lf 8117396129536604045320) (lf 13691846788) (lf 13691846788)) (node (lf 13429788193594314358860) (lf 972875381952970802) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3195245)) (node (node (lf 1368103) (lf 122609640030244) (lf 1368103) (lf 1368103)) (node (lf 7315628109) (lf 101159096745996) (lf 7315628109) (lf 7315628109)) (node (lf 1135043461982863540) (lf 1098997064119681112) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 98966515908636)) (node (node (lf 102816619602099) (lf 14966128700) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 1062930883168141332) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606975724) (lf 131955757547606))))))
set_option maxRecDepth 524288 in
private def p29093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62a1efc55907bd39a62568dde9b6f0b7c6db4d9d88da36720ecc2e303b10e8e24483a2889b1214226439d89120e721cdc48907350e8624483a084d70b84135426f85c209ba138c2e104e10ae616f82b885670b7c15942b185be0ac220ac4870829104e24384128823121c208426985c209a2136c2e104d91036243840c881f121c20742f385ba0bca22ac48508a911462428450889f12142274453890a114a6d5c4871b5537261708dc89ccf00bc6d1466f8e2e19ba6f8c4c71be11a6e38b869a9ccb043c0994e63839a398603681be8def12cc37b4e5f8a02141c25040d98232036272ec049098e0cb272dc5d10b96084272cc0970126006a72bce4d0a7d19e62e7846d0c01172608c808b02d110e63588678821304242e483c7087139562e882b29ca706d41594e51805a0c0a214c4870851393e5e98cbb02462db2726c5210a3e128238ac7170e29392e5888a9302462aaa554ce4b1552049c0948a8295532aa40918a909c972a8c5458125161d392601e8e4780560162722c1cb037939062ac8e409c87121c2cc831b0825390606083da9c7f117445d4e3d900a128215ac2df056938ee01e8058979703245e682a5179538e61c3830490830a2c13e88409c6f02dc1ee4e35900a389a719c02b01ae38c600b80589c5f0f941a589849c5738ac4c44e2d890e10b2715c97f07c22612714c211003606cc08b82b69c4f00f40ca4e25890a121c1eb4805898a1304318480190020f1c4024e23816e0f6a596c5d105692c965928b2707ca2cb2592c3ef07d22c926e9c6431ba5388632282f29c3f00ac02f4e1d84de03b402f4e1b82e611bc70b42b785be0ada70cc2df0ba20ada70bc10f0271385627780750381384e4148e0e9c2314b429484a09c1f019c0d84e0d884a22026cbc41f083a221a414cdaf0cbd20766cb882910320a3c40e482984f209fc4144e0b8c3e18542e04da989ba36a4704c06b0361366e2638d9a9c0f033c096451b8c4a188430f818904e2057c0ec418b8c4a18840c581d8838f191430140878a360b6c04381c69c0b18e41744e0380ce1a2a700c4ab0bc613f26ffc4ad09b6019c6ef81af1b5e19fa6fecde70c8218c26fdc489090e0cb26fcc1d900de026c1b746958e3a1a526fbc7f509ea202a6fac091014d0f7e06083de9be7010c04d832c9be301246f7c1d3032537b612b8d9a9bd71aa4348c7270d2137a60a98165014d379e2e68de58b9612826f1c5cf08da180a1cfc48901360e7a0a3c2d90302146c0e4814704a9376e16f85d91ba7147c3184dd1890a0b7c2ed86309b9f1564060820c827b1524250858f0b0104ee09d814d027936fe2498dbf09f9373625e80370621372e038849b03863696089801a8ca334d43288afd035231522e1c5d10c6116fe2e186170b7d34be32185fc97db1c04341468b803e0e0c050807c8ca312d469c84b318aa34dc3288bed096634dc25a8d390d16150c697849100ca0064251849907ba10d41bc853506aa369427c468b8d1612cc69b468b8d163152699c4db1b891a2e5f684a30d16136469983471a3e0de429a84b909f2370e2498dbf8dfa1c743764d3389b20de46df468b896a34e4328cb83004e06746588d330d16194433f8dca9a672fb4693807519be136c0328015092a06bc0e2819297db374425a8d391ba631546ed8dcf17da00a42598d370946125c24a8dc30326337c0e284db02fa19fc328868b035e0fcc0358d331a4e0e1c6e683709bc30d1c17f4dcf98aa374c24a89e913d60674658819303a2373a6efc02702f9377626c84f89bb708ec1128bed19ee00ac6ecc0b50035375e11b817c9bab136c27c4dd3807a37466e88cb08e031c3c3804dd1833a31526e7c02b003636d405280589b8712540ce8dc29b9b0fcc1f58d33087634ba6e5c4a302fa08dc68a4dc98b3a03c41364dc788760f726e2c53509f1370e6588dc18396064a6dfc4b31a6e34d4251849500ca14d46df84f91b4a0d4a6dfc01507220e4c1948d1e9b7b12bc11d817c9b57167407884108d7b1af438e865e8e3319c4375871889ff139425040df85b2038c2c482550b521a64393871081b3173c228406381be004c06c406180c6003c03044fb86f236aa245c4ff091613ea6ddcdb501a936e6277807506dd36de2ec82b29b6b02cc0588168873f14bc1cf4607891214bc1d146058c0a18543034d95848236526d5c0031b5536ce244839e8d731ba435c4db18e3a1af2359c6510d6536be38e868a81bb006406e46d78d6a1afa32cc6590dad36b600084b9061d1bde1c683048cab195437b46b58caa1ad26d5c4d906a536a61a9865b0d1d369e27e8da58d7a1c7437e4da3896a0c12361c0b501b9196e32d86c28d2f1a5c346c70f0d19368605b80dc8a3303ac077801a8a2b146424b85149b3f03b4074801a9b3b173c08884509b3701240ca42eb85aa0baa6ccc23d0b0b02d4106457f8b0a12642bf4d9785120a0c13b88409b2b02d46c9c54f041936460a781570271363e086811106e136360a881590271362e6c68d8b1b1e31b410b8d049b1b363411682150452312a6c7c21b046230fa6c5cd8b1b1b363411082371879363662e821d19f9362e6268cf3044a347268dcd190a6a346a6c4c3ab1115361e1d983a50eb936161d883a710f900860108d85003e008c59e4d8580422a640138a828043008401280291509) (ReplayFast.packedGroup 6 0x1d4a44fc4c70092065a07cc0f9126e26744d9802f11a2227c1bf89b9120312cc182489f81f224dc468802f060a03e449b88d11cce2674312862f0c3a12cc4da853f137217f429a89a1113d23464b288d1004e2402468c37505be0b8c78389b909660e2448089a71346234426b84dd037a266a4d1cf3912c92346034867f0d0e36c4333835300fa0e4c05089a311a23c6e1a38e509e0f0dd47838900934326744d089b29e0f3c8c4b284ad133a26cc78382131cd21a0c38084fd1343179c4d049bd85c60b740f1499d81f224dc01786f713723d0407c8937005e1bdc4dc8f43136a14d47918e67137a267417f82d70946259427c86fd0dda12e44d181a91e353d0e07c893712ca3c1c1098375005e1bdc1c389b9134e24042568f23004e39a40348f3b8cfe1a1c3418db10cce1c041a9807d075e13e24d7c4b9061503e607c89bd135e12cc4dc8f231e7626d4341870112ca12bc29a84f91e830e0c48049af81f226f44da83f1135e259478481a911a13cfe1ff8f3d807e0caa4cfc0690d1503e64b28029019203e44d783ef01ee26cc4688f3b096a00b434389011c720c1433389a706ea01a404040f981f20b8416e85b5053d03e64cf80f501f2234478689ae9e7725940148f399e7212a44da4f3992ca3c1c109817c9e6f10ec23849ab8a9a15ea4cec5451356267279ac2df05c23cce060855904213cc6271850e9e5f00b418049ab85be0b842a08543042203044d54f2389b63c8c4cd4f2d9e3a01f2002c003000a06c434b81fc88f310ec23c4f2b85be0b8c7454f298a9e082a793ce9701013c9603380809e470b7c17184d709b2070c03a89a69e430a9478fc4db1c1d3c7633186829e370d1c4684f1989660e3417e4f17867612e401a83109e2b12d47284f1387fe388a788c02b1e1f02dc06d4f0d896a3c261a58e509e0f3c244ce8f071e193c264b282e105ba3c24786c2e10f5a0b8416e829b04fa267a785c54d1c6d3c2610b829b133d3c1e16f82e104163b3c2a78937137a08ec4b24f0585c20b8c781c03d031d3bce20f8ef29e03221443e83af0ea53bfe1ea84149d23155c7484efd82ae115273dcdb307420d9473d4efb82e604e277cc11b0bb6114277bc08b011a006a153c1050b8e0a9a77ac59b04e109562c580e704a93bce072858707f538366cf801b040209b26fbcdf7100d365e6cb8e0d11693bc6093812916913bbe07884148f8f038c07287c68217042c09940bb817e02ec0b44eed8272385c08681c09dd71d9c1d488aa9dd30b7c08781689d4f02642918ea69dcf043c15b4ee582220d7c2294eb1837e149c7584ee3917e1d9c1d788aa9dc314bc04d83a09dbf084c7678d8a9dbb00bc06d4edb89ca06fa76cc76711560eb44434ed7821e2cb276ac54f0b013b4e258857c9da3057c13846a38d4604b2767c0b504111a7e07884128c271a7c3094ecd86c204642294ecb86b2185430c84531d9305646d946a38cee1a8a0a5c66f02953b1e21c85ec9d8b056422944938caa124a330c6b50cc13b0e09d8d8d0272029c01580551d493b060488523062a0e82741ce8305b53afe6da80da9d270b7c7494ebd80561c8400d4ebb96722b1c0d38b049d7300ac75bc72100b13ad601682fe9d6719bc35582da9d6313bc6d94e6b8b9e39aa660cb131982066c6354eaf8a1614fa756cd9b06993aae01580da9d53125c24f85809d4f0c641d0412b819204aa2a9c5530b3d3a96085810d00353a8e08881389d4305a413081d89d3f043c70c4e9d896a160274dc6170c3e180a74cc4fd1d2f19a43824e958b2a18c2749c5d5056a3a462a986309d1f05d470b4e8d8bb20ada0d6c62703b1021e0d680869d1713940de4e89896a0c0a743c1111cd53a161748e838ce20402740cd9f04dd39fe2ed84549cfb162c07383fc887310e43924e7b862e128273cc03d032539de25982fc9ceb03940804e738c720baa738c11108a539be263832a9cdb05640534e6b86b2114a729c4ad1c3b39a45f684fc9c0b046c2ed84529baf0c541ce4dd3819204b26dec315074236a63138412908318fc17547298a4a14fa393c39f03cd1c2e353870a8ce319c435647238a3a0722390c039007605a238fc52307411c76291853e8e2f0c54209470f95320fac56346a18d420a9a386c0c10ab2083a384c2e11c39037e13f80de8b9312142e4410988fe0422383c2e31ca51bce2e68dd28dd701ac6d446e985222102358c2d51c091abe0148dbc85db12bc6eb42db85aa0bb212ac2d904a9072616d81c885d30b5417442e785aa0b9a353c6b10d5d1a7e358869e8cef1bac33b46718dd619c2006c6a700191a2635386888cd31a9c33446cf8dd21b3a333c6e90ccd1a4e38486928dbf1c5c36f46f18e461c82370c7230dc11b6639186d88cbb1c9c32e46db8e4e1b6a350c7270d411a6639386988ddf1c1c38646e58e0e1b92352c7070d491b2e38786ca8d831c3c36046638e1e198a364c71f0d911bb638e86ec8c9f1c7432746d38e3a1b4a309c7290c25124e37784928ddb1bb4249467d8de6124a33dc6f10925052e33e814a8cbb19ec0a5400d8cba003232bc6570019194e329800c8c9f193c0064e558956375a16bc02f06090a9e16b82a687f712041fd43fd89020ff26c4c3b11b11036624280d89c430b7c72a4e0985ba3882596c2df165937b62638dec831713747044097812e)) (q (ReplayFast.packedGroup 6 0x186c243848514e20df429f8535112e0f1c449473194ea0e3c7c78a471462059c0aa802f09660c0c1f18a591e120d1405389fe8197032c39849f1890a117444a49d389ca1442065cf8d090e12244e989f1019629645238a1b1f6e285c1fc83931141286e0b3848702aa121405388eb0142286c3b140cb9f1a031c06584870912292c1c98a0f1cba3edc4d681a311c5292e0aa815d090a1224452845d02721e5a065c485091210dc1f080cb0142292c47340cb82ce055424284890196029c525cfb7142628d61c988a493e3289c51683e11461274e7c6816702aa3c3405389f1144e237c4e980a1090e286e1e3876093e3059c0aa8f0d014e12d40178303068a3e344f88a4713ff23ac3ac8a1693e3059c0aa8f0d014e12d40178303068a3e3424489d3086e279e4718a0f01420e4c3ae49d3890a200a398cf8d02ce05540ae848512ae252409a894d086e274c1f089531e1a232c05380a10e61274e4ab8129128126de2548dde931f153c05a8241041d23be4fa821d1352279c4e982571b291cbe1c58f86818f1cbc52e80c71f1a292c47783e114d923be3978a5d018e3e34525848709123e9451a8927143639747db89b7131e23ba493c3f90726249a4adc15502ba12147338f8a924f121c24488a08e5f031c25a8f8d1496059c24381551e1a10ac1a289f111de286c4ad802f0e5e29b471c8927014e28d43acc0a107261d62397c457018e3c3447789ff1f1a292c0b3848702aa057424289270272029c05081290e5e0f1c39849f1818e121c786842d11de16d407a89f094f300dc25e830e8eb7389424c83048caf121c1a5842a819712143b140c794fa121c242875b12b6032c1f583f107e6031c5258a5d14da38941ec842b1f5e12640098345069629e471c8927143623bc51a803500d20e4c32b8fb98d823d9a3adca7d02ce121c0aa8f8f14960f9c1f18a6d14ba10ac1a2834b124e029c50d88ef01421d641c98fa514691d66243848509121d641e3875a931f066c4c74fb7890e12247db4f4b892a3d2a7dbc03f068e0c9a7dac0a107261d6a7d9c38d1f6312cc16b4faf890e12141f58a4b0dee3eb600983d89f5712142448fa980ea13bc1b94fa78a9e083a7d2c3871f413e8e2ef84749f431214244836d06d6004424b83049f3f0d1c0534f9d816a036a7cdc54f0b053e660aa815d02713e5e33186569f2b0ebc4504f9384ae0a6a7c8c41f10693e3e24384851f113e362a68e249f1704cc2394f89816e0f62482c90f1cba24127c3c48509123e16271836a9f0700fc1934f818bb6046c15b4e6f809239ba7bfc6470b81170e32185c29cdb0534736496592ca1d9a79dc06909b23cea7bec49f03813de677c83729edf191c2dc8f618c4e14fa6e2cdc316c52cee2728516964713942894a9783963b6a4cac4e306dd24c60df849b03251c3e2778370867700b4017801d0022003c24a84a3092e12d425982fb05f20cec1f58931132a2cec3878a971ed239a43418701164612445b1c3831b892c8e73486830e0219fc36980ad13462c8c1b8836f086a0f3c1fb832b1dc206740c98ada932b003c008801d06760fac498899507d606a45b14995801e004400e833b07d20f941f589311ec2327464b8c91132a266424b84a3092a3dbc6408371088206ac0d18c5d1ef230ca7b7c99f1ec719a438289a29ec3003c008801d06760fac0d4893099e30e0c0508082926312546c18c9b17622ce47b18930953b01a41be807c9263003c0cd8cdb032607140e58dff19e10cee24a833b1832306c5e28aab169a3d840cd8bd5032607140e58dff17b10cee24a833b155a2a645578a831ede067454d8193038a072c6ff8a9c8677128c24a8f71067624c47bdc1a9179124c624b849507c60f9c0d48bbd17822f0c1b88441126a24c40d581a3176e2ecc7bcc1950326074c12f86310b6e10ca7bbc471022211ea7bac11108a93dce2198591085524de320843286770cec1e4c1a9178d0cee0d4833b1b621bf44d1433b86fa13640348f6706aa0e441e383c906522eec25c833b006a24dc1884f7183522cf24d1c4d90a6a268a7b3c06909b23d9a7b7c23715453db625c833b006a0c3a36bc4b906761b5a7b5c5d10bfd3da611a8b149ecf0df41a94f6584ae08327b1c2351ac13d8611b8bfc9ebf187c30b8f5d8af217fa777c59d1ddd369e03484d906fa369c1a9467d815e08740fe867d02f93b561208ed48cfb1a5433f41858962160a0c1c0f905be0b8c0c281830cfa193c26b806503853d6e16f82dd0f5f1ebc3d88f59857a1daa005c00b03f93d5e27185169eab16d42bf471b8d4e1c6a3dfc63d05b51e9e3df81810f4d3d4e05b80d69033125c40bc49f0af51df616f82e105ba205c40c82bd0ef93d461ff832a9bd3126424f8516937b2fb427c46d7806a0e4c1874005854a001227dc39309f61b5c6d640f981f23c146f489bc9e4b1b5c1a9468f9e421a3c3338f249e9f15341ed4f4d8a9a12827a5c49b0a2d3d26258857b093e143a7a3c4950936144a7a2c2df05c23d0e05a82109e831c6407e4f39893e15f2791c00f1e0f005c06d49b985be0b84171818f002e084424e8190832f082c104849d002e065a4dac06700f926ce16f82e3134f13bc03a81c293470de427c49a189b61bb24cdc99b1121267626e83529337107c44d4965883e1d8249bc6b50ca523466c3887d0752) (ReplayFast.packedGroup 6 0xfac47b895b06ea0e3429f88ef11e5157e7d2816702aa06a447f897b0abe25fa469c8eb11a60fa44bf81a911c524164828a7507d6291a482c3f307d2294a475cf8d11a60fcc4cc81a911ed234e4c481a911d51d7e3af8f8d11a629d41f88a5891a70fcc1f78a688ebf1d7c449c3ef07d2290a3afca4707ca29623acc53f0ca702841c985350ebd157e053875881bb037424384890abd10a61a28a5c81bb03740d488d281bb3edc48289770ca603747c6893b07ca26c447d84288ca73edc44989a50ca6259a4afc32f0605236e197805e8ca70fc44d689b0896f12e425d84b712be26c446d89a5135a194c46949ad869626a601688968ca706a432949a1852a10b24b4c62d0c3614fa4afc4b90976257c4b4889292bf12e425d83e307e2257c49d4969897212ec7c6893b07ca259e065890492bf3e3c1e6493b890e12244d68e5d141d10a61a5861b0c523c342dd842891b7121c24483450649234e243848911b639744694905890e12244824939833a06a44694653890e122432948fb8b6a38b2465c8cb042e08a44e848cb93c608744e74751879a3e3c25880cb1f66245c490802f1cce0e241818913086e21fc1c98751121d21fe242848911491d461a283e11239124e26a84d909251c0e37a84d48ddf0d14181468b894a26821e6c8fb0197032c34583cc8ad7006400880d6879b0f3406e8934879b15ac06e80cb1f4a3e3c71580c71f5625a426d84a516c61c0c3338e03079915ae4c980dd8196031c377875110fe257c2b580dd1f1e293a2b5c487091212ec25c88ca81bb03740d488f281bb121424484a901ba24e426b836b06e600640088375004e06744dd8e49013e15ac4da40dd80ce009c24284890cbe19fc4db81a9033a084c47989bb0056392404f89b500f60dd408f80dd06d924e66d786ed1c1e151c2a182a313ba263c540487f8dde031c316861b0a6a14fc403475181963eac37780c70c5a188c30d815d1276272c3a8887f056e270c29f85350eea1f5416282c111af122c5f68e68914f084c031487f890a0dd41c2847313911d460aa815d02720e1c242848906d6125c16b46ef81961a2e1c48f868ad7199c34389b70426036a265c237136d0f3632b88ce84a70e4c53c40cb8dde032c1e6887f04a615ac1be84d900d2229c06384a51f1e1d443458e69033a084c46b84cb12ae395449c89f692af12944498953934625261c986fd128b36c47b349398a8624e2265c37d09b2129426584f90e06199c54e809f0e6124e62528dc491af06a447b8e5511ad1a2e1e6887f0ad6094c7c7837d018e1294316861b0a7e268c34588ef0dfa36c47b3839312891bbe06583cd10fe094c2b5837d09b201a445380c7094a3e3c316861b0ea21bbc49c85df1b4e13f43818667153a14fc050839311de25167db89769273032c1e6887f04a6031c25288a70ad601a41be848508ea047c7b180808ea3121434386830cce24e2398c02b1c62036a377c2531cd2084c06384a5114e15ac1be84d900d2256c25a8063023e11bc04087510b06197c382854109f2132c376456b914e031c129897b0ad61bbc3988e688ddf031c4d484a50d0219540d488df005612d47868303145a0cbc29a842309a915ae0638a3d13ea3e3c5138543094a178c72a82370d0a1bbc2b583e30b42285a49cc701010213f408f8fa28d1701a425289a31d2e1a2a477c4a5090e237c471806909b214d44d186fd1b620d541e388b2914f009c4bd8027003e094c06388a7119d094e12988f3018e06a44c94253947200ac1298f070056017c7c78a4f1f6e0d2c50f892714c5094e0348f8f149e031c1098253047a264c4ee8027136e02bc33f86870c9e199c01888ef11e600ac02c809f06f601f2477c487091200d401988cb943e39744dd425384263e3c52780c702c618a44f988cb0482280c4c9826d13ba12a401389b7015e151c33e867f0c9e0a9434a8031139607ec12989ff1375232e7c78a4f0c3618a454085bb07c638b453148a79f6e25dc27dc33309f521fe1e68fb3019521ee27281c08ea3009c3348689010226dc0348731834e06744774653897612e42afc9671cba25da1e6c0cb12920f3432944f782aa05742428f8a879b031c3a8862d0c36121c242848906f60e4c1998731071a257c29f84a509b214d47b3887f114e228c35f8db10cb60bd432a86fd0cf6135427b8541079a157c2d085df1c4a15ec60547318912222a329c0c7128a12242438e5d12723edc0d188ca8197032c39889570ca625223a8c487091212ec25c89391cba2512329c963018e194c1f689528ca7194c4a6843702ce055424289e710f625147db88cb014e0d043a8487b890a1224199839310f5279e0b38155090a12241a2834b128a232c0538fb48ca701a424384851c4a0f6424e84990152005c7848dfb1196251400f8393006a194c35a8f6c8e63032c0b3815509121cc47c78a0b143629741a2834b014e279c06587311416286c52e83e714952976243842a9497059c0aa83450696288c053875911ed286e7c78a1b07c20fb45294a3191c63edc5074a1b943629a23a8c0a10ea1286e1f38a42942f38b45164a0b9f1e289c1f38a3c9353121c24484bb097226a472e8a0a93ff072c0c749b1890e12244d88e5d142527060158897807a017a449c4870912270472e8a228e63032c51887311f623e3c52380c70c5a))) (q (q (ReplayFast.packedGroup 6 0x40a68148210a06b084412650318ae23842430c8bf11560eac44347a5882e40c23c3c7a5057e0b2c3c347a58f4a0af4430457d896215f26e9c4651ba540ce72184a08d3b15c412646938d261a72818cfe11b2d30161e38c04a05f0ea44544cf397d233cc1118c4ca05b03041ee500383fe400c15a4dbf89b236fa4fac9f50e9940ae101855a88731884313843896932f040138b489c5f043c71782b4a05318bc31680b91f69409e2198650a04b1e2442682c510e1408e45f841f1165408625f832c8b8f12042e3501f978e089c624501d81220e7280dc63d10dd40661128be4962f40641a08333162d406659783351acd405e34f8d96a02b0064107500d897e0c92439c4952019213e10f8cfc8f1721cc3c582c5109d404e68e8be9044e33ca808c16b0f11403e4378869074e219a806c4970a61402e273836ea01313a40df500780e205a2802c1ff165a400e0ab826c9af703c47f482708b4b16946bd4f41851e3d02083c1070cd53d0621186769c5713a40de46b19e8216a2356c433082508161028e2a8cbb3e042394107820e1972174c49d093e14c20a1c16b02860ba233bc0c902de0b2c23286b102871aac356866f0cee050a7e7c0e30b123f3a800c28310753ffe136826b01da064a39bc2b30e6e0ad27fec117037d04b6232812c9ff7108c4044e07820a0b047034ff989be14427fbc10f03fe0ad20a1c14301f93fd631086190bfd1a8e23282a7854e0b1408286a29fe7137c28949578a56255a7f8c20505693fae0788feb1ddd3fbe317862d1b6a035a3b6c2cd0ed93fb621184210fdd3fae2ac82709fd315642504fe7840609b27f2c23919213f8e1138c429fc314642094fdf8a9a16027eec11107b93f6e23484529f93104c7e4840c887311540ab8414825b17b421c812c98ef039463b4fd98ad220ea7ebc7eb0ff60e943fa4fd5851e0a243d8461385961dca2e3c5c70c253f4e23786029fa311b47384f979f2e02027e7cf410b4d3f36078827081cf039c1fd4781819203343c0476b819203343b54c418c32189c14c85ba93970a5c2dd47199396310438c8c9a9f9700fc1ce4719844e08ec623461385b2162c309825480ff038c13f871900fd3f2607583dc9f8f07fc5964fc583fe2cb40ab82709f87114c226811507b53f0633889ba87fb161c1fe4c4193962f124e8c9d118813efe6da80f29f7b0eac4344fbb8b1209fc2d4414b829603f27dac0bd02d13ebe1d587fa8e331c640804fad966e2c841be8a929f47046c08983dc9f17040438c85a69ebb03c4137405b802e016a06fc42501bd04fe05d83dc8207188430c8f5c81ff040c09f80fe8287050c0964e85808a065263bc16f1d0929f653e8c8c988331dc5dd822718813e1e38682709edb00ec20a4f6388d217f27acc423117d3cee02481929e0f16d41504e87808a3a1a780c047080e0caa77fc1bf1dcb004400a805e9d8700f401d82709d0f09740ca4e6b8d561a6e34d82549c6b0c241fe40838b6a10ca03fc5890b51000e041800300fd38be11e81329c57043c15a480f8ad2159c4074e2581720832707c173026537ee01f83288e8b00540df473780e206fa395c72b0e6e0b143a2467d8a8e19f26fcc3791e7529b62ca8a6c934712b44d14cf1803e33c25b1c4a516c537167828e349b4f0b8c6fc49678846259a2e1c2df0b85367625289a293e3118c4f84d878b2a3bfa153c2c5054d341e2358ee4981711a47354c0388d63a1a383c5d90e0d2fb6048871e97bf12146ce4a7d867a0ccc6384a7580ce136c0d74a7188760dc2536c51900360c742094a5d82e63b0a52cc35d012a0e72525c03f0692387a34fc59d0d3d291e2a7823f0b01285e50b8f00886f35b46bc84371ae128e60888450943f08bc1198ac69437174c08883d108d6114250bca17075a0edc4544a178eba0eac3b24a0b88d60f72501c4bf0651010e021816893ff361c3ab83ad111527de4fb876507621d5a4fbc3b7076622624fac869075a218a4f9c9f317c208745e049f3846a087c62149e782e602340b449dd852a06424e8c9d1044a088c60149d197be08ec68349cb9396344411d8be2939708941118c1a939303e40ce819913d9270e748820e937705bc07e49a5898e379a45ac48111690aee15d8f5892cf106c45a49578a4e12824a9c54f0af524ee039844306e1249e32085b8921305cc6fa48eb82ea0bca446c379072622323afc23b044e25aa3adc487090a3eb43ad40dd91d603743af891c81bb3e34484893b01ba254c06280cb12423e94493891292a7157c1e6493b87c23e34484c75f122d241629a839307f2228a47bc23f041915f62a7857c91df032c46348eb91d6157c06588fb121123ae0d381ab1e1a233a471c49f0a21234e469896b046a2742469c223043e25ca27bc38d09ed1d7e2af80ca8ca716d414e455f8abe126425a8e250ca626641f5897e8ca703742af84991c4a12d448284b31f4a234c1f588ea8abf03742af8f091ca200b43af86f71f4a194c47183f107ca234c7c688eb947a24bc4ab8a8091c712a4516891d12a6298a469c4a9122e289c4a98a4e8ca738bc4c2897f07e23e344cc455f81ba059c2438155090a12244698fa50abe3e341ec8013060a1bdc4b48375014e238c0d488ff12f6194c4c948e3818a008446788c711be23dc47984a91e761aba2afcfa50c5a186c2af88e3118e) (ReplayFast.packedGroup 6 0x19042fe508b862a3b8270fc6430a463abc70f4f9f89163a5c0014e1f81222fb4484803f1f3e148c6d986430a7e14046c78e1f1c1d421e0b980a6a0ff15b44934f9f82e62fb40488f9ea0d7190c29f50698b22104a830c325201a41762618630a0a3125c1b9504b871e0bae2598302835b06b4138417182e20baa40bc4b1102e1442821c54d07ad40c624a849b0a2140a602e8039007e0e82812c03f00b9406e01782fe81bf134c06f4fef89c214427f5c6210c2a14fa7c3c0f10d3e36ac7508f8681bb037406343cb86a61b1432d800d079619ea3d1c2bf0f45217642e90249fcf222443182cb0f25198633080029fa318ec80d4fad8b2e3f9a7b6c59d1fd508162ea82049ebb173c7e84f3b8b3a3d72750c4c71e75361e0758d869a0f175c6834e4b85c63a8271fc03f1ed93626297852303c932e665c83c29b0b17ec1274cb39966069c0d08c2a996732340cc8cd0820732cc081908520be40c25c0c38306f22e026bdc4bf094132e636486fe996714ec0819085210d30ee62a8c2d9962067469a47d18342069c61645799972067462e4437996634ec0ce8c56874b004c00b805e8207040c82e8ff50a76040e3e88579086e412c0818057074a177c04f86271876328c3e88579060a0dd481881db1c9635ec7fd8ad920b62e946468cef004e3a626bdcffb1af335f4647819d19a51f4630c83a520d51dc63ed87d10ee12b566bd8daa886f394408143a5820610dc1d2850d1ca119e601f8a02874b10dc83084df0206188430c86271fe612642bc83a503b605dc14988731dca028c76d8ad50cf238bc1b8813f20523624208824d01a6146256ac1031fde2b521d2c43720d20e946c24437a0c2040c02a8057210e076c0bb8299014610dc83f852b09be188430c86010f3f15e42b884a0886f41c426f862110e614c41748513097e41fc1c4904320a23f0c7d689671af21e7c21b8a35899e201a21bc4371ace28d46b6479f9c7e1e7a843d07f210d32ee6a98cbb033a3192843c6190c4218042bc8571210d35e66bc8ccf033a322a830d04b20c2422a6c4c52b1e7a40721d2cd89074a2262845c1030c4218643009081805a1bda7f7c02b1fdd0e966c483a5115141e62598e50a0eb040433882e6a0e300f483650578c42189c20a815708a1412e1a58102a0773584661819d18d93eb631786210c5a412c05d8ecd0035040e0818d738a76417a3ebc7d720e206a40cd8cd695bb13040c8477584fa20fa0a1c0c90285040e3ba8103210a189c61d81e51f5a07146b9821320762adc5448dff15b940ee81d819b193e19945b2503b986a19945a94fad839e07926b9d03b1ae52b4e5978ad3033a2afa725c6210c3213a471590571ff91dd63ba8c3b15892bc66ff8ae290530e0c1bc8b988d1f0e9c45546659c0620a453a4103987639b43ba90550bbe084c04f86210c32040c2ff8571047e090c8438b2d00420b940ed81771c56029c6fa808b20ce2b345628ad90cca392c5738fad15e21a3c54946658cca0e0c8444ad98a6a201a562cac519b232640cd8b36958b41d4562819d15b141d60d49078a0cf0e1c80550438c42186482150518c42189c7f08ecd1f9140f681e87e09ae740dc833499d80d62672603c3e507de35ca5e5c3f107da0f8c60347d58faa1f8a06cc0d913292b5631086190c02093483a84728faf2b54560819d16651dd626f85df0426027c7368c3b210215e42b885750bf6144c77d8375210e0b940ed81771c12029c828823f0486398c3ba877795521dca3bac6650eea2b340d187d717961dda332c021159a307c84489b50cca1a9416882d3054a048c5f1508996be066c5b74775a1122b340d484cf20f604a43ba5089835241c2843ce1103c942160bb8e08a107188430c8600a103188430c860120ff0e3483ec4b31fe52a1e543819d152541ee5af81a316a141c664981a3185930ee2608c3b03a605dc0f24c7fa0e20a7a614cc7f034630a283ccc310346326283bc24f208e091a83acf81205141ce127907184ae0932837c4a91b052b2e8378acb15862ac40d08ab695972b2c0d3819915ad2b2e5658b00a0df41bc0d5819f034a30ba837d06f1846068c62c506f8352066c65a506d8982064a835c6210bfd41a629781e49bdf13046f74acb833a2b2a833c26f0dd12b26573819d15912b368338b11157206745665067a0ce31a40d18c24a0cf066c0d48cbea0cb035c126506388362202830c575086540c681881e4a0bb15e482e505f8c4218642ff810320bb15c47264d859b0a21da651c575124d30ee0e981e503220a4c7044c1f9876068c0d48c1e987730ec0cd8ca2a0b712b42528c8ca0b3136470e5057847e17fa816c55920593a6626d80671d3201f2818c6210c3217fc0819030a02305bc80850538c4218642ff810320a5415631086190c05414e2b88956a0a318840538e6d0116402415b504f97120dec695504d84fe3f3a3e8c2bd0fa1412e317862d1f7b02ec1ec47d58faa1dd26c2cd85110904fe317862d027d21be4318fbd10dd412631f82da909709e44255047816a035a822c46f1cda3bea821c6012083090c09d503f82ae01da81ed0390ee540ee30c8627108315d42dd470b86b20e7229cc63f0a721c2c42047d5857a1f5281cc2bd0fa53ff67108ffd165916962d28d78a06f053c0af80a690bb217415f82cb0f05217642e82bd0f41)) (q (ReplayFast.packedGroup 6 0xbe41e08535132213e424783750d99123e2478a5110ed123e4948a6f091e19fc3598961143a0fcc1f683e712ba29847898a4c89f30f0429a84b31252264427c8a1d12c21aec344848e89f312cc1e085350f1e26421e0c2f90966128c24184f907820ee436386b312c21b8c4c88a1d0f1f0d1c381c1a911e11b8e24183b90d8e1acc4b086d10cd2047c367830d12ea0d1c67888cc87830f041c186cf8e0623f21e0c483132224a4247867f0d0e1acc367896107822874050834711e113e627c88770d9a125c1c1837f06f2247c48882ff00220cec53889148d9b12cc494838106f629bc51b86e305fd13e617c811f0966128c241847f06ea0bd41dc8a510da21b3434486e50f1e13e44948a6f08ce15a46ef44f988fe0c3427c891e8f1f11fc4c8898709f3178423342f989661264241847f09f2264447e853507060ee436386cd0d6636c43728961137e25d44bc82f90f1e21dc1c3898707ce1784233897d024a0fb44e689328f1f0d1c1a288cd130603dc1f189331ea625f217cc2f905f621da27cc4b30946125427c8791005a1e3a3c8c9290a6a120c23f870305fe0dd41dc86c70d6636c44b0834f0352243448888c51bf60d6444147038e061e3e0d488c48e070d1c1a5890d12361b9e25c89610b461b4e359870289f312cc251830d09f20dd41c0837b14de28dc37186d31bbe084c11d822512ba1b0c4ed46d389460c3427c837509660e04537837b146e1b4c371c4b3092e004419d8a7114991b4e17f84b30cfe1acc4b08a1d068a29841f183f1149a3d4c4ae44f98966128c186848309f219fc34386b30d9e25841dd8a1d013e02844788565805a0d1c81244f98966128c186848f89962802186c4830a6a0e0c1dc86d10d921b3c34486ff0df639a427c848b091a159426a400991ea2494371800914d612cc4c686e714ee0c3423cc02f07e62562186c38307ce292424182ff061a1a1c36783bb01420fb4476834b14b50c3673486af042636844ac4009896626343738a770f22263401384b314ee0e0c25184830cfe1a1c3418df90d661b4c367870114660eec05088ed005a0bfc2598a770946120c23f8481068e2864185830d091a123c00484fd079e177c23c8a488dcf009c53b83830906120408f86e70cfe1a1c3598667010233c400388ed061a00b46f08a188dcf009c72a89fc8dc726344928027096629dc1c184a3090611fc24082f505f61e3c08f8a5114d6178423386e30dce1acc334808119e2000c00388ed013e0c348128a1894a311fc23588828f1f24940138a770f1e0e1c5198df90f2339a4357821300c625623c7c925090611fc535838f07ce2924528878f06b21e42528c1251ea6256251dc01100b128861ff83d6940b00641ee49bf890611fc4df49cd9e26260a4cbc3a501ad250e109823b1e22250a496c37505f923d649688f492bf0044182494589c629c2496c94506ea00b41828945096629fc1c1892c928b251447ac8f514f606a44cb434f890611fc26c834e928b29ec4a2895f0d8e1acc85b802d12c228844d7c34700bd25862418481135d257e53d894509060ee4016895f12c214d453f82eb0696299c1f786f714e526fe0348350928b251485988f4928b24b44af8961065e00b41758a7f090611fc240830305fe29ec24a8333067a14d45108a67007e3cf41ff8a51015a0efc32c83cf07d212445398b63070e1bf44a28a3a877f120c36683bf013e01724afca7b217226fc51d8a050d8e120c6e08a7f0a6a27344af83b89b8342e44df8a3b140a1b1c241847f090212cc4af892d077601a4050835111ea1afc78d86b5135e2882502c48308fe36c41a880691259257e017895e939b26fc51d90b9090611fc2598a7f09b20d3c6d886fd1b3926fe85c802f090628147d9838714fe38e480d849509460cbc85a899714f61bfc29a83b90d8e1acc0d48dd5033a23d44e689bf216e3702502d0b9005e120c53990bd14fe281480d8305065e126453d853507721b1c359903314ce3a9c71b83e114a140ce240834b068a23d478b8a209d4f29cc2418a67111622641f08ea706ce294405b801a940b42f4539802f09061204502836106be0d644508519217e299c1f08a5107a240cc43e833d14f540ce17a9032a17f29fc85c8483090229ec29a90bf065e0d2c1a283b911ea288436386b31e2d42fe2418a7f14f614d4454843310fa191c85983330a7e23d433c8a20940b42f453f8a73090611fc4528a7b0a6a22e4291853f0c8622f42f38a04a16b0cbc85c8483216942f601784b321770e2418250b9925a0e0c1c08a7f1f6629ca85bc483090200c401f830d144142d636483b90a6a29ea859c34114f507ee2a381faa1630ebc41848d191a221da857c56d0ae6255a856c2e10b2618c2387c0750e1d42a602490a8a15716442dd4747809e1d1a854c4c70651429e2cc8412a14b3a441054fd98ac63f622a8c5550aa218c2851c5950c62155420a50a18a961524318509f81a2034c72c49eb916e0afc42b472381121c8a4f4c9eb13d205a284ec58f0b1a128284dc649053223aa84cc6471cbe16342b685baa12f164484ac3150e2e057c1d05093953a1af47b34ef381ca161c31e82db0d5619bc36f871513763bcc1f585a687fb039420f83fc8ce319c482450918c120b6a847c5cf0b96187c21389270ae63f2418d8de6a11b191414c88408bfb) (ReplayFast.packedGroup 6 0x228444083b1076622cc5f6876089970d44095c00711ea04ac265838706d60dc4008806f060211fc21383150e3e225423888bb074222e42b383b50ec6040c41b465b8c4e0e5420a46598bfe22f2265c38708760be400388f507830b5c52483eb12b104ae27584e309ce0d5c21d835f06ca0f04265838308ae001c095842705f904ae20b82f911ea120c23e81450282052430588ab0ac622b45ef8797019204ac33a866f0e2a03f47dd828f108e21a4170859d0c8a18c2265c48311150f0617c8a7686af11fc401435188fe1204458430d83963a8217cc3c106ae0d4417c88f5094e001c1a28f1b05fa0c0c1c3801d005e1964186834111ba23244668df90d5d0c3629a84a713b60c344bc43c187820d5c0038f1b0cb50f061ab8351068a23d400383c103520fcc181802f12650f061ab8351068a001c47a83f31e360c0c01788c887730dfc1c1891e86af0d44003835706660d0478488d886af0d4447a82f9094e001c1dc8357061a25d21dcc2f90a6a0d44003848312c21adc36583b907060d5e784865886a323d417c8535094e001c24183570996276c1a8867b0d7e12e44b086b70d721bec36584d50772168c1e046bf94120e1c71c82fd0d6b00b41a64351899614d4241837f07721b1c359835107da284233dc4a714ae1b9c50a44cb86660cf4508435791ea0d5c33d84cb07ce0fb4520467b86ae001c33d8341067a0eea33dc2f90a6a001c47a89db0cf62904515838705ae0fac4a8467b85f214d44ed800711ea0fc41f1894b144a0e1c16b44cb94ae0f8c522435791ea001c1ab83ed1e36132c32dc8e90352261a265c8f5094e0be429a8357067a132c4ed865b12f20c34488465b88fe12041c3843b10ee235444744cb85f20e0c1ba853506ae0cf447a84a7000e1b3c17e43c18706246a1abc00706ae0eee78d88e486af06a44c1435186662582189c35911410be617c8375000e0d5c1dd838d07120c4c48d8a2b137e1afc35a86c9078223947288f1b065e1c0a189c00711ea0c4c36386b31b62132c4df891f07e60d42265cf09090228bc46e83f31e2e251c504802f0ddd0c4e0038f0911ea196c1f983130d7e1ad41a883c1119200bc181832f068a258446c43519e12120446288f91e2e00bc377890c86273c24241847f099624444628351062601944838a970346240a32dc91f078223a2265c3c1137e23721e0c48306820f021ddc929000e0d5c5308f0911e20d0417c837511ea120c05083bb0d8e1acc6d88961137e287451b8345070e0c0c537802f07e625721abc2f906ea001c47a8483067a0d5c1f68a6f070e24a451b89bf0d7e1ad43648961077628740508f1b11e10d5e1ba838d07120cf400388f509060fb448f8a2f137e1afc35a86c912c20eec50a80a11e3623a217cc00705f20c14016865885f30be4003802d06090be61ab8fb105f20d5c265867b000e23d41828e7711ae0dec00888db0142196c4ca8a2b07e2251a32dc8db09020c543b08df502e61e64064865a91b723941f888c891af120444888d589060c5444546e592aa0fc452b446787da119a371c4e3094119ee2658007069a0bf2265c00711ea3ec478486590cf60fac1f984ca8cb323140d488fc899739dc1a28007060a00447848fb111ea120c32c84cb119a25d405089610d770eec266c6cb0d6d132e0038f0911ea132c4b081a90999132e35d8689099606a446a467b9192196e0d489328cb3196432d837b12c21aec34486af12aa252c4a289468cb723f44be898706f625144bc4659942a2434506837b128a2822266c2fd068a23621e0c0a107750efe1c0892886af001c47a82d712ba0d3c1f88a60869f0bf41e08990864b14ec3184313890611fc03584dd06ad0bee241847f090222c418a88a485f3001c19782fc80130ffc215400791ea12cc004800714ee0ccc1a08a1d11e200fc01688da800f0be40038a5b05f60c941c383ed14d50bee52d833f11da0cbc75a400785f20cbc24c800705f6292419d82fe85f70cbc17f8eb5002623b41ed833507fe2862003c2f9131a1264251848309020dd417d8325070e2494535802707ce1784524834f0cfe1a1c34186b30cce1c0427e848b07e612341db895900fa3c4c003831314310d3e3578e6912b2084c787432586ea28cc26c834f1b621bf470089fc85f30cbc251833306820cf419283bf06760be41ba84cd11ba282451583eb1496251a266c54309b20d3c32d84cd0cf50efe24a83bf0cb20dd437286e311ba28ac79f8a088dcb0dd451286e3869e36c437e89a28cb312543714325867a0d04199832f092a196419286e385fe3ad400788d911ca3d444704325892a0efc24c82fb070e0c921dfc8cd12ea260c79f897c864b0dd429a86e3064a0d641df4325864a37ec47283ff11c11b8e48688d9142a28342f0894311ad0efe1df88e5144223821dfcf3d0dc60efc5208e3708cf0fcc4a843bf8bc200fc29a847f07fe245424583bf0e0a1b9434484670d5e39a408f88a712951b8e52283ff14ad196629a834106660cbc24a847f0902150c19d83e705f20dd41c388e9142a00fc6fd83bf06ba1964371801a85f30cbc17f400991ea0be400449db89060de41a783b9139b1b2435f49af8a461e46323853e8f1f191c2c885b88e07258450846e381520f3a366c03f135d13e600b80d6891f0d2c03043c186961c0a17cc4b30932)))) (q (q (q (ReplayFast.packedGroup 6 0xc541d08675896a255a095c1470cb204ac00346598a560c841d0414785f2001c2ae860f08fe11f4305854f0a9a19640a38883086615bc2da88371b92212413b88c313de4284199839513c9051e20b8427062a22ec770871f1dde205445c884904fe169c38886910d32051a32cc2f908fe36cc1ce8523062a220c23f83cf11710f06003854d0a9e12642a0892d07810f3e003854d0a9e15041d883c10a6a0d041e7854d09323c3418182fd071a238401788e907d223221e7cf0d11e10f0623f84811466276452480af079e1b5436089bf12490be6003847f09020be41e085230cb215042a7854d08720c541ca888311720ec42108a2b1482275c05783cf0daa1b044df891a8cb3189c29380071f92184625a8d7a8783001c23e8db307420f0418a8321025712d409582fc899712c437142f985f236cc1d08359062a119e17d82fc878342842a6854902c2104217cc007096a001c17c854d12ad0bee25a800685f3189c265843882e30dd418240878c32185c84a4009893a0c8433a40078c2223d4003800905f60f0432c808705f205c452d83f112b105c6233802f016e0c140b886cf0632006c23c8ecc82e300bc0b8461191ea0be4308800905f2296a233c359060a00bc23386e508761a841f883eb14811a864a883e3129519661e0808705f6002400383170a560e6c1ac85398d6a0c121e0c48305f200241e0853911ea296c4768a3307da0fc453589591f66249453b80a1003e424a308c3e31491175e08a801a8a730f0424184811142021c17d800905f2001c47a8a5b069a0f8c18e831b14920f4c1e8843b09420da400d802f08ce1b921e0c8f5000e0be400482fb005a296c18283ed07e20f8c5358959149205c62358f52810f120c043865910f9021e17d800905f2001c47a861108fa050430583c10bae0f4432c89570cea102c190847909420d941cf8db3102605640b2809108a618c43a986a1110a0ed443b8a51181622242b188870c92218c7f3853902e213cc35484f10d22021a350c47d0de6191c4448563110d19d64ab839b07420d940af8673a14e128232cc00905f2001c72888ed067e296a2ebc00905f2296c2408881067e0be40038e5111d90f0617c8007078223d2265c621072a3bf4208439782b20e5c22a4439881e10340af862707410bee23f82fb1106002417c842114b50bee23f8483114a0bec004800711ea10e444a84cb11720ed43b1901d01220e84273895f06e1132e17d848308fe229424088b10a461c7c1cd909702be01bc1b888bb0e2e13ac27185630c2e196221cc47f0906229417d84811162296421c82f70a3110e685387170c4e16541cd812b86b61282004c48308fe12040958009116222941cf843907fe0e6c80e852303cd10e6095848308fe0024452848111620be400388f508720bec1e0ca4907d60f0221cc39b073a189c153c15f0829002609586b100120a9c1a2839b073a18840ac8454854f1ac409584cb073604ac35884cb000e148c15386bf090210e445944cb868a002221cc481203a1b3c3b08469076a2242153c0090d6204ac00388f509021afc45b85630ad222d441a83450a460e7c80e8c4103d50026358812b000e120400482a70872132c35f88b689971ac40958009054e10e400384cb0d9e11a435f8674899704ac3588009054e10e429182f9000e23d424083ff110222cc1d8889108d2132a21cc4811b660e6c0ac809107fe1d8445b88810766302c44842a780121ac40958007054e175c358812b00121b2c00384390d46222221cc12b0c4211547ba86b100120a9c21c84050d961ae400386ef07620edc33984690d8e1da2339c5230c42115c003860d028a050423d879510aa27dc4ab81030ab620bc0f78e0705821a8433946ef82561ac429180090d96001c46086a388d20bf2153c6cb090222dc44085cf08d211544488159076236cc29188b2801310ac09580070d62175c09586b10dde10e420286b9000e05043108f7500121e4c42989570ab607bc06486a28013001c358812b0012115c37786b9087210143108f75054e11541db86c70e050a9e29186210282216c153879c8e0718840a087330e960a9e4ab855b01920a9a377c00702561ac421583ff07a21b9e4ab839a80131b2c00486cf87360e743108ec48d97113422786211d911ac617c800711ea120c24088a10d6222b42b188ab084e132c2418481114223d435888ad0ac622ac21382f9000e0bf4181802f08d61e5c06489588d9337e473446b9823639fa358c48311ea001c17c812b0d6211a435c888a8d63120c7ae87970b9e114c0a684810906228420b80c90996109c45586b104e60a3c70488688d8f05347288df48d7f0f444ab46b982560be4492837b14650a9e0f782a68baf0e6c6d983ff064205642e9c47908a910e621c839a88f3174c2eb84a086a3148c6d9412b82560be45358351000e23d423c830486a3120c240835106b2228435c835106b204ac17c800711ea120c265842711551ae61a88359025623d424185630d7222b2358c60f0282052430586b086a304ac23f8351117623d42b188bd0d730e2430246af8c1e0504305828f0b521c6c824467b81220e821a8c12b06a20be400388f5084e132e53583f307832564189c02f060504ae23f848102560f04458848309020c4a1e0c2f9000e23d4265843b078119d624184811122) (ReplayFast.packedGroup 6 0x38e41ba905914511c6e38b89d504260b7c17084b50a9e2464108898100261bdc71c8a5f09fa28a238bc98104260b7c1718717138a3cac4d38a5f145213f448c471793f203e416f82e105c60a943d347139e4208746d7867f1cd11c4603484d9043a39a470e867f0d0e36c43338355010210d41628f0b0cfa28fa381c0dd21411bc62438e948ddf3a4410846e583a2064a371ced7056a17542c146e182e604da36ec3471e2916a62cb826f04e2080c150419f833e068c2d446d583524222367c5d51fe11b2e2e881c68d931924363c17705e51a660dd81bd00321a6235fc495093a160a35ac191031e126c3a246af8c9223aa221c649088511b6088846d02711a9e23786048d4706ec03690068d430a5c2c985c08c6b18d406f44fd895a13f206fc18101bd1a6624d849f041e3ffa33ad02d1ddd183e1a58eb48c1b08f4150460b81fe17b60b78eb283f702bc0fd45eb86f6352a2f4c62720e209ba2ebc4e306e1143e7df816880f7009c0be8f1d00f513f601386c889eb20a45d3837b1add120e6a283931a9112060ec81e488cf36ac6cd43c185c203a47da83bf8b2609b21ddcea502650ee66da8eaa86cb136c27e4141828226221abc0670c9d0bee1d787fa85f3005451d4141818e06742af80cb124104b62598f308257164420641078dc21b7207ec10701f90456171852d0c61014608c85d6800f001c24187fa8013399c09d4007800e12d417c81150256021c1ab80510c320024096814109420d946d98091028b27dc1e04141822a01441cb8006825b0be408a812b010e0d5c02886190c2a001c7658359180617dc6d9857b0b060e5c0ac80910c9204b44608889076e1da2096c2f9022a04ac04383b90c2a001c2ae860d028a050430582fb018a090409682b510b90bee17c81150256021c17d83b98f261e741db873285f70be408a812b010e001c2ae860d028a0504305861101923f9c4a8833d12b104ae1ab8051022a1854003855d0c1a05140a0860b09020bec1dc8ecb180617dc3cc857b116e192409543b985f612041ab8051022a18640038891072e22cc1da83b10ec222040488e7a872f191c321857a85f30d5c08a86190c2a001c2d882f906b20e6c1cb83ff08590be600381150b62105c02882f911360bec2bd86450c86219c44c84cf0d5d0be600381150b62014417c85f705f615ea153c433085a0c5415342f9822a014400384b5077215ec2fa83be840b37248168daa80a30814003854d0932045430c861708fe120445882a7062a220c17c841100a210841dd405188fe013402890370ec50be6102847f022a185c30c80070a9a120445885e9054d0816003854d022a186430a861709020e5c1ac820508a228e40ab846709ea104417c879908c629141f28e6712a913d608a86150c32001c2a6839706b20814228815904fe0e82233c1150c2a1864003854d072e0d64102845102ae05641d08617090222442f4841084ff0d140a34205822a001c2fb86150c3215341cb83590c1a0504305848108ce11ec10284f50b6210b2102c8b70aba191c325857f10d608144f5827e872f0e6c1cb8db289eb120445988b70a9a126424f88910a1e13d45308a4d1cce0f944ae4467822a001c2a686190c2a185c1538315072e36cc1ac84668bd316c42f442a7854e0e822f4c315086511f6258850e88870a5c47543cf8a9a0c8a0a4c11b0d7239040a443bf877e29ba1a7c11b0293176c15a4115822a052213fc27f0e4a1a9c739427f8bda17ac22b846109e622441ac838e829312043fe412b8c220b2c3ee4115822a057c0b2809102560524003847f08fa1d8c45d859104fe220c1d983b7112a22e429190a10c6214fc25884e109420c841c4839a84ff164421387168293108c23f811502560d3c441831501221d8c003855d0c1e11fc0a081490c16110c424827f079d110e2ae8eef205a372413983cf809e3e2a1a7c47f025604540488763000e0edc45c8523069e0e66258853e869f059423e800708fe02443b183b71172148c85083b3112a1684757857a85f3295c1c0891a825704ac08a834f07320e6c1b2859902ca11f400390a105f10f0643b8753076a22121ccc61f08160e5a1a7c16502be11f4318834f06420bec23c434f882a11141cd4323896a15ea095c627022a057c1cc8415000e153409542f98d32001a095c2fb12ad0456003855d0c1e18340a0860b05f2105c32c812b069e04542138315073a1c7c1d0835906ca226c191854d0d310c8e7779057108a115c13f8fcf0b4e032438987950de22f7c44e8df70bd104560958007022a110c6d9411585f210cc095862105f219d41ff839508aa045408c86b90d963dd4291852706461964003855d0c1a05140a0860b0d4611a4350801b1e1a1a6401783c10ade0f3c1a0878111911a8644487930d42214a351d0af08f519d6003839d08870d640a3434f85f20d3c21386a2869f110c09582f908660c541ce83a1000e0d3c32d854d0ce90d3e2e7800702ae100c2288bdf0bf6414c00380630bf60dd41a783830ed623e21a7c007096a0d3c53b444386ea04ac17c80070d46109c18a839d074212d4733857b0a9a415c32d844308f61ac60a781328d47001c1ba81468c23119430846a188ca0b14308cec71ba5051e25a82fc8257051c0958db30c220e7234cc4b5094118462938611000d04ae0a380070256)) (q (ReplayFast.packedGroup 6 0x16f606e85bd04e61d422dec2730c52058c0bf826f0c3620fc2dd8e2d04e618a40b1817f04de20fc30d875f0b7a21fe2438966907f09cc6ca88cb12d608544b9475f94d208c44c247518ea21d7c49f822912811d7e117823513c51d464b78935045625ca13bc277107d035601580d4800b0a94002462387f237321efc485090e1d7c1ef893d12990dde06e817f1272068c46741378c4627ec30d84570c060ddc43f8a251f1a27ec09b816702aa1224258850b0ea20e2448b8a270726283c78d80cb014e224c1a28a168ea30fa43a88a258c36188c22b860113f70ddc24288bd13f6116c3d049fb890a27c645e879a93c3116c22e87a10a161e7243fc9e108ba21fa4f0c4890f2d0f662438485015202b41ec8a529307004400c80da912b142c3c8437788ae3e6209bc3771306115c0aa815d13e204da1bbc377090a278444a49f188ae188c30d8fb10c05278622d889c927b294c11d897e8ebf1d7c4b18935044a24f23afc75f13c2088c4cc49c9893e126428943779f420ddc1c08912930712144f8879508b21e6a295c6270c3214ac2938a110b7925c64e4898291b703e44fd819d12e1162614988db200609b430a8588944319242c483be864b14f41924a1da03e08ec80c4a198a0614242504a158a0a143484e4a118aee15bc250487790ee2836750869e9413108c4554a01816a090406d49ff9f0208424edc9db01d6103a22fc77f08be20da4fec5cf1ec527e620f8c7693ef06142dc49ef88361ff2021c047008504d67528134844f31b41138c3e93d7026400d49e59d420e7c85449db881a1a7c2ca820c93b3173c2ff49d78c4e18642dd49d5819a0a0c20d80e51f820b9a25fc02f1e1d041e25f905c81cf041c07349c59f2220ea4dfc38b1f0926464148790931b06745db498b983e2b2455949898206252a4c3c16f20e9260e07c898b034225b24c0c591084e3dfa4becb65033a2e1a478c15b11e123b6216834c91a300ac476470381f21c0a103c9ff11a1044e0898206919b0a5446649798b9e3f6a176c02705d904b61c4812c92eb163483f496187e2301a4afc46f071d25760488db28d831b044ce40058a8e001433e495982ea3a8a4aaccb3187525463a2842c929f2f1c10c8c489297190c7574947996e35040ce8c5a8dab1b545438a848213057c0ec4107820e042207fc04f01fd25166ae8c67044a34024a1ccc318da066c58a45298a520762499c58b0b7e164c14d48eb852623aa46dc61f0c2e236c15a4207840e0ae2496c1a3035230aa494c6471cad24960e581e4924316ac2d88630923f189c30c85b8923705440ac8e39026924662c784c880bb00b402e48bd88ba119445e491588aa113c2e7847a810f021c38e49119cda04ca338c16f0ce226ea420cc4f072631422c5c6470b71039e2c580e68b4f19044204589829e0bca23fc59304dd03f623f80c901f909ee2c4827b0b4d243630f8600920f05bc82441438c7a0a3c0a140e7878e039a481c28511fb0a4441d48f98c9623aa0c5c547031523d62c985bc91e3057431848ed8486036a34bc59304d5062e05782a503fa1a5c0c548e9821e0ac2472c237046a304a470c61f0bfd17962158f73082907de2f281f691bb097c0ca46d58daa41ea46dc14d05e5236656287d70bce2b3246bc1751c112356291839a8c0f026c30348cd83fe0efa464c237188523162aa83d69187109c3c748bb88ca1e5245cc4b10a2522d65ff8c6b0476358a458c8b1046e07da458c8b1179208845da48b1843e08e462544458c62111438d48a58bf217cc3184425884a20aa448c5770b7d223e0ff82a0910f01cc1b948838986164479e487d8a4619e23bec31b1e9a1df226fc4df09c218c243bc59d15a921a62a6858290bf304c5e0822517c11e8e11882291aad1e2e12182a08f0b19042e04467873e119a15ec78b057a1e14165885e857b0af43d14867892e3ce242dc74510ab03046d5485381d61df2424c54d07b92116036806f09e120a631386190b81208e2b6857309411a8632486a0903f0b8c049807302d120562c8859d0539204e3228f6a902306fc0dd87a789da0ad23bec59108211dee5e2821f188d17ae048808b06dd0f5618d80eb08220f5425041b18bd62e42005c2a5001606c23b1c52320410cee17f833b05f91d4e04883508e97014c027873a8e8b16747e64725862a19ea233c4671cb913be03a84ef037d1c6e2a883dc8e2f12d42c147118a9a371a2f2c225046e08ec5ee41f783ee088c11a8d0483ef300410e8be6830719147e94165892e127c2c1415393f2054c0ad8183129e04cc0b28123123105960b281f70efa03e417181810ef507de0c1894f046a26020c1c98105be05941708ecf13aa00bc0c184b51cce0dd40fb8a551f6638e452f8919145212b4013871083ef115c16f816505c23b3c4ea821d02a6056c09c8f5a83070b7c0b282e11d9e275410e86250c3a29940c18a550c0217943de418394ca12bc16f816505c23b3c4ea8545043a189430e82e31f66297c2ff89190bc6208c01382ed0e26207c40881f70cfe1a240c189c482cb03e40b0816502a6056c38b89d50e36253c11e8981033227a238dc71713aa3cd451f871b07d2295238dc9f90e36299438b89d51e6a28fc48c872514be3ecc1f5894e8e4b1c6c532871713aa3cd451f82130bc612ac1f5894f005e3d144c0849905ae) (ReplayFast.packedGroup 6 0xf6a539c35d1b652016324880494df01140c748fb9f860f5a089c11311f529ae522816694d3247c4148a11053528fe62d8a3f17e5299e2c982950b4d299632085c294c7105c80b4a6187e2065252fc16707e229140ca4a5b84be059a52bc179053e09740ae49db9b9e276a13bc277104d29562708a538baa1282479c6f10b32128242fc85f11e63f8c6484a51886642ac215476188361d82527c31b0991293620d886a90db116c4364a4b9046275a2ecc5d90941292605d83da948b166c2cb84a0948711e40288452948319042d68115104513ae2758166947f088c67d4a3d8b5a16cc0b340f3803203ca51dc5af0b6e059a51bcde713c528ce0818ff89463137c288810313d128be036809c945b3cec2184a2b9bca145a514ca2b14522c42515ca29066a351a514c33306822c1a513c6471422289684e85ba9447034477b4a1389be1bbc28b4a0f93c6281e30f85a693f7167c26f48dd898a23724f4c9b10a21279e147900e93c715d44e7c6410bfd272e30f86150b75271e63f82a0899b13341de49c381e605724dfcd1d04762fa24d8d09d079926662fa8628932718a42504985846631b24bfcf7f0b7e12c484e497b9d4a05724bbc0391f9521a625a88688e5b0324066872c92e725cc5b084a516bd25ce25484ad175d25be70989b492d705640af80c292d306e400d493f927e1d02212c4251075258e28c841492b70144228494d80ee006a226c4790899250605c80f2927f1fac1d687fa8c4b189422949399272385249ec519081d0d5e4da83570cbd24e677c8fa8926b08ec6ab492f8a8e0832495c82b10620eac41c4921889613ac1b94449889223c248ec5e70915245e45683ad0ed1244e23c8452921f0abc0e1454389b212ac2a18dc31bb9242e03480dc920b0e4c84948ff80a20d8403b48fb822e006a479c85f0476088c68648ef86c2113a473c1171b49237e039837091a73bdc05342279f0240b20fbc1f7044e2ee2467c67b205116260ff8588919739640ec48c7839613ba022c04500820572452c0a502b9228e154815c91270e9c3fd488d882203ac06d487f80560d4a42dc5d10c0120fe2918db3073e398240fc07102b920162c989ca8ebf05d4732475b82ba3a941a94759896206140b285490a960c9428847558b22109c2e040438b3a03c47c3885b00363bdc08b815c801b00340214751801a3ada083c00d020d0c9600683248e5f00344904721801a429238dc00d103d137e00684de888b003422246f3801a1c6a377c00d1149143e006850e8d8b003475f46a3801a1a8a345c00d0ddd04560068114877300341dc43c1801a0f0232bc00d1f7918c600690a28c5b00344e14551801a1542314c00d2141186e00690608b87003485645bd801a279a2afc00d0b85151e0068e9089ef003477440bb801a02ea25bc00d1d7912360068eb8891300347254487801a3a4a242c00d0e4110a600686f287e3003440243d9801a37121e6c00d1bf90dde0068dda86a700346dd4169801a36d20b3c00d0c610576006816882ab0324211904c828300342f785f50a0a38f209bc027004a2eda065c48d06a500360aa8137028200b437b8429026e05041bb8387001a059c4c240c791660eac450400d801a0f8c006813702820ddc1c381551f6e032c316861b090e12245118a81147a0fe41c980c70a7e14d4451400d826e05041bb838702aa3edc065815d14462a044978a3d14a60e4c0348f8f1ece258c1ec86c5004a031c00680370abd05760ae8f8f07e20f320aec13702820ddc1c3815d149e289c48b84fd12fd10a632b815486ef0ddc30d80cb0c5210a42dc80c70912121429a8a810b461a3c44d448586ee186c0658629085216e4316853f090e408a1bbc42902aa031c25b862d0c3614fc7db80cb090a12243ad8a691426290c53185430a6a22345168fab06d6271c48e84d706ed10a6307815487bf3cb44db43cb824601ea1bbc68b0dfa2d8a06ece69004e3cb2065c13702823e340aa8f0d1f6e00b425a895b0dee0c0c71c8375065e031c06e8969096e0ddc065802508520f7c5098a63145a00dc26c84a500d20e4c1e5442982aa01345188a27149e094c1c98fb90d6d0f7e0aa813702823e347868fb7005a1bdc25a8e39018e25a41bb83e501950dde2438489123a24ac4898917120a243a0b3c15d14c628b427e891c82ab04dc0a0862d02ce186c0aa848906ee0f7c46788ff08523e9406380cb12ee25ec06284f71326029c3ac43df87be057409b8141118e23bc0628fa511be13dc27e88f289ef04dc27b814086ef059c0aa8377014e239c4c2802302ba04dc0a084850912151c48e80a10b7a28b4397838706da298c032807d1e3a39a22dec0a10a8e057409b8141091213f4531838d0eaa0e4c0cd89b08a8f247409b8141090a12241c1837b14c626fc51641fd8a8e07f21bbc87f0c3618a406383770b710f7e0d480c683df12742c0415d87be0374063819d02ba0f7c47d8985107e07bc1f2897e87bf0f7c4cc8a07046a032c49743df87be25cc11d875e87bf08dc11c883e83df0f147c68f8f07bd058e00c81c082bb07bc314861b0b7616f4243816702c605540ae8967085a27a20f7c5bd03de273c0b1862901ba05fc1378d950ea107be0f7821f043a20fe06588fe83df07bc469875f8196242a2dec5bd0ebe266411689728ebf16f41188229140d))) (q (q (ReplayFast.packedGroup 6 0x27767368de493ab1b3434f89ad9e063a8c2cc89ac91b7191c0f081df082e1eac1cb88db069a27bc3c78377863612d44d6829506ed26b6323829b1d46358c29f48db882e07840ef89ef0b221e3c36684b50d3e103429c8f031d4615346a48790872f0b8407c81810f9104fe46d813f03c20e5c73e81df005a1b340fd8f03112e0d2c34f89671a29236e09f887c872f04fc1cb887d95ea1f663ec8c69034a2c423ecc1a703562ae21cbc13f0c8e077c0fd8e790b1e32da0fdc1fb189a30940d08c6883f732a40d38199197d04fe09f81fb04e61f62198cc49053d04fe0fd813f03be3ae41988acd11b6078463b829f0542097c736842d1dde21f44d682f505ee26241cb85bd1ea626ac839439783be41b40c9853f093a0e5c8398f531c6e11ac52e49ad83be26b400785bd060a3d4c25a9072935b41b40c9853f092a12741cb8305005e41ca43ec53b0a7a12cc6f2887d05ee26247a98d5d20e521f629e8fb11d5e41ca2f5c3890bd50cc60ef81fb1d29010e170804283f707ec198813f08650cc61a581fb90fa04fc0ef81fb06621a7c6cb8d531a8a265619987ea86633c0c3f58331197507ee43e80a3014a04fc0f0805500ae0a7c150825105c21a7c10989671aa632ec5c78c65136e31dc12b867f02ba33fc34a805103f6195c6a6487d827e21f41a4843290fb0d1c0ef8ea1027e3fb465d47e996220cdc5834331867a0cc46a3413f84e604fc43e87d9959a07840ef817f1d422fb451487e90fb237ac3d4487d90fa04fc0f0842713aa07840ef8533052a2b344ee818f092a12740078305131224a40c7800f0dee297424183891cda278243ec13f03be3af209fc647014a028c6bd82e10b2621f471f89950e3a14fc7eb802d00be04fc24249959c7e21f46bd89ad0a760b844ca8593064a3b9436689191432155c138802d1b3d265677284050ea63f5a202c405132a3d2a71fc87d1af60a540f0842713a921f66bd887d0c8e077c65d90711d6e14fa6bdc87d04e635ea09fc02d08560c0c71f8499027e3afe223843f209535ee0f0804d1af61f8243ec1df082e21f475eceb9159a3a8451487ea9d730d3474acea1159921f620b86471d2a21f475bc2e10b260a5475b86471d7216e243ec71d0a7e21f434f89ee9d7314ec285862903093ade32385b91d5e1c747eb80571b453abe19284df096217bc28b4e95882e191c0f081df05363c0c751853f11b63a542848503150e358c753c6cd12313a5632381e1082e3a8c74a853e9d47147c2908a689d2b078414d84170c8e14ec65188db1e96358c3c789ee9d27055c4a0850f049937ae0b787231bd60b9a748cc551a6a06a457e4e7f804e0f7a73ec29105161f924cbc02b132d1a4e34987229cf742642c785a69ce7147c2908a1113ad395e0bf819107e303e41f84e559ede15cc4944ca38c86328c4ba853f0b1e397a725c7451d423bba3b7c7f10fb219dc3b74d7b9af61f22220c44108e1171e3d587fb0a3a171a71ec80b10123d043b94a0d941a1d12716c19b199138761c48f5693ab1f843fe87b902de27522e3c80b0fc21eac3fe87c90fa618e40c085c6930f116c40147f38fe603943edc9870fb5384e5228fc49a33223c14f4ca99952067468c4e07827204ec0158ea490670c6c18e8a428c4b056c312448398ce2c3c0d48d5888bf120c6a8845f106527860c78191093a005c14f842707b6113c4f04dfd82ae01dc6cf4df980e6270a6fbcea50a1d37960b98a5d1f6604ca23fc47f0859358e2d68d629bc30ab405e821095eb2bd462681a91a31376e28385010a7a427451285ef0649374e258857a8bbb046408b85dc9b8b0b846cf801b02ba02f413849958a7a26542eb840517da173c0834405814602944ca85d717da3cf4780840502ba112c19248df80a2237a6e0c019132936ee71f842a9b6b029402a805714ba3ecc1dd4da5a06e23326d0caff1a7606a462b4d8786422fb26bdc0e3130d35a636f8e7c9ac7137c50849f182d2035a4e1c485138527864f089f09abb18a42bd46738c6219ca6a4c59914311b3601686cc8b3316642644a4f8b32293a68ec19919b525f64be8b529a0312cc7974cfb8a4a41c2501c2df02b9186e38e861a8c3b1874317853e8efb147c80480152042280c213877d118521f6290851f03be3a840f080a5007e21f481080570692230c3178a11008629a2637c6171ec11df625a877c911f09bc4478270984f0de45ce449398e6309c63784a50976124a661c103054132de2dd8f0d0b8131fe41185fe98ef097414f4c2998522aea1dec37b07791c2644b870898570e0c6214b19892a12742bd49cd939a35a41a08b18939b0ccc19a8b36877b0e4c1de89cd133921de6158c7109ba31ea266c2530726133226ec4dd00d60e4c792825286ef167443b83771f0d312634f896698870e4c620cf67139a0ef25c0cb81209d29fe16f82a914fd307e038801a982706ec07986a2945b0a845164c0785c2301a605cc8d03562afa603c0f111463722601c0f10b3a07fc1384bf38c8617fa5f0c6290a8e093256ac5010a0e379c5354ac9948a09b2559c02f05d52a5e52282708bb313c425043d594da0f546c345d58c52160215cc2b90baa176242ac8551b91294e16f816706ee294a543d09d0b712a0626f851094ff057405c892e90cf12c4433851094f714342828a4481e700540794a778aa2) (ReplayFast.packedGroup 6 0x1fe23f3c7e7046a08745f147e79a06088c5fe460d9c9218323d5cb49004a2d6a2d4c15f0b522862306c2f900560164740860d1d8505560b58154828314340a0478f894a34ca1e5c23507951e2614789f8883305bc20c4783808e28ca13dc63d04f517ae27185ea8efb153c47b4119823223ba3bcc64510b51db614b8a208ea7155c6f0472388760e1c24b837100321bc624c83dc87e305fc1f846e384763da236fc04703c518460b586108d53043c371441988323bca0a1c42302851a4e6768d65199e13746b5469187523bac20fc41f1141118623087a08cef2e0c1bd8d268c7308d411b8bf48c6b0b5468a461d90ee30e230dcec31b89184e11b822118890a0e24d8015032509de13b82790506206a304c0bd02b917fe54e8e971bb90b1e32385ba857717fc15d88270582213215dc2bb058e20822ffc78905761e0a2f4c9f317f631941118cfe8b8f354c63281a9161916f630289d908e5161e20e886a8a3b0aac12644cb8aa2113222ac5190821108672685d8880f0df4485440580e2070a1fdc0bb0de50f1e2c8878487333f5480087e486ef141c3218e5f1bce1bc2184ce4d02cd0b6e479816685ab1ee4165c3770eda1f9a146c6430c050a061fe87e084ab149456e41e1a13a2a1c2f7816683bf01140c941c98a9a09320cfce3d0fc104fe40487c910161fac31a87aa81fb1f240c087aa811302243f540df85020a3441d4089883a1ff2023c1e10fc20224023813f03c2077c0cf81c904aa03f440487ab0fd640f43b9863d01be0b1c3e487b90b3a401212ac1c907fa04fa0e4c089033e078473e804703be03f40e48e1f10121eac3f5863d01be014c26987c9160203c47eb85e9129507260b98089033e3fb40f08e7d039204fa07ec19f03c239f407e419f808e04fc12a819f07f9095632382550b7615b42b98e4d12e2376c29f42558c56376c637419f8516067c044813f02e607263f580530595067e323804703c2077c20b85bf10523dfc70583990a7e18ac2c7858d0b22164c84e8ddb09960a2c27287531dce171a044c1e10fc2067c02381e11cfa077c40487ab01fa18f40b78ec105b61fec354851d01121a440e4817f03023cec3e4419f83c21f84023813f0516067c1fe82550f720b1c3b942559cf6283a0cfc0471302191c0ef819f1c3e095417085931bb616ec214853f0a42208a12ac7ab0ffa1f243fd81810d2609520cfc19f008e260409f82d50ffa202c1e382c9057e1ee46d287d285ab011c4c081df0f561ff440587c902de18e40c08e6b05b5067e023898113dd011e0f087e1008e0b547f681e1053e067c17082a1027e077c18486430206262429f8ad51b0e3f5a184c27307f60c221fec61310150c26184829e87f7013405282ca861310cc1844397857e1f4a184c69f1d42054a165c2cb10150b56023819f05aa078414f859d054204fc18481030abe40f2184c047033e38f416ac1e1053e03c417082a102e60b54180c1730146015402b897a85ab40dc73680a7026616f404580d101a6006a0cfc04704e603f64b381df10121eac3fe80fd0c7a05bc2c382db0d561aa436f87150d220ff40cf83070e462fb43fd415395a624b4668819b191903f640487fd0c7a05bc0728e82808f07843f082d5008e09cc09f815317da03f418485b50fd6014c1fd8feb139a2fcc40585e316720ccc58d40fd860216440a982d50c8e09cc09f81e103be013405280fd0b6a1eac1cb82cb101617fc29d83250a0e157c3778de7207a381c193c03d12310b2e1658639057e1dcc30583270fa50c060a982d5008e0c042158309962e1faa180c15305aa011c2158bed0fd61ff43fd8309005a359c6388897033a33120a9c2d5008e191c139813f03be3a840a986cd080a16d420387eb0f560e5c029830107f63fac29f8bf30efa202c16582bf0ee63b9c3e943fb827e14ec7eb894b10160b2c31c82bf0ee6182c3e98173064f031473243018c8e1d4c291871d09c60c0451d415383be3a8418382d5008e191c09f81e1084214ec0a984050b5e1154193808d1fae421c4a587fd20220fec40544558a760c1c09f81e10ffa05bc1fd880b0abe387c81e44058fd6014c56941538c8e011c210853b060e0b5409f81df1dca220c7c1875302a61eac3fe839702de0fec202894b1015054e29d8647027e054c2dc87fd02ce05bc1fd85ef1015108630e8420860312cc1c485170602173c00885d688433fac30d437785920b1c3bc42d5808e058621087ea81fb1e3c834869f02c226b2023c64703c2077c46d87ab072e011c21388c306ee230c21381e103be2752023c1df0f5607843f0864704e604fc3fe80e5078e011c2d785b508aa2fb43fd808901fa3fac5f9880b05920b2c15f87b90ee61f4c0b98e2e81fb07843f0816f05aa04fc29d89dd207a1dcc6e880fd1005115613980470b6a16bc3fe81e10fc205bc323813f060e0fec40584550bff3fac2ff4455827e078429d855f0dde297481e43fb84e60b2431c87b905b60a543558d690f91011e3fe83c703c2077c1a68ea1008e14ec0f087e1027e27743b982c70cee1ee4651880a878f03940f087e102de04fc0ef804d00aa015c080866b0cde1b6c35582db0c1218e41fd880b078a0f1c40180510b9e11545ef84ef1c3240f21bbc3770699011e3238feb18de1c7429f8f6f020e0cb428f8ea3096a1284023854f04e1)) (q (ReplayFast.packedGroup 6 0xd2c493883501f70b5465d40e18602044c02b8055014a028c023809f0d9a0cbc13982131b52006c032807100ea05741ce843b07762974070829f01e20974062811f009a10b44b384f5083e11ac7c4845f07be320c07d880088bf2e9c5d2849317310f7e06e83de81f731ec6478c8d18e22d6c2678c4281c310ec52e805700aa02941dd80c50602028c6d4801b00e2057407086cd00ea0e7403282130226011c04f832f04e601342d082951d260fdc2138591025637940e5845f0b7218cc07d445f823e0dd42378a0b0a8212f422f40fba01e05bc75980fa89272e544cd8b6c88bf117c24980dd17222e345b3899b171512f622f8493095a03743308b6f172e2ec45ce84bd0bc636fa330c535033a2dac5b48b730726178c457449387be2dc40ce8bae87bf009c03d83df095e360a22fc661092630bc5af845f18e5124e29a84a5092612e426a86f50df61be435986670e0237340018d9d16d5198663a8c3116c2117e3308dcc88770294051830100ae0154366804711c636a400d807102ba0a547498427025607940d98f3320c90c0602b8055014a028c22f83bb02d2036c051805500ae117c75280a5077605a400d807706021b3421d829f01e2297402b8055014a0eec062804703ca3b84139804d070e107a21dc05500ae117c75280a50776028c0b4801b00ee2974366804703ca3b8414a8df911de27a4095843b070e0daa22fc7db05420a6c2c9845f0696249a22fc34b0fb6028c052887f0536011c08981e500ae01543668273009a1a7c4c4801b08be1c6c4f784f505aa1fca38dc71b04b223da4c4c87f017223de0fb87b888bf0a6c150801b11fe11d41c7871b123e117a3edc7db014602946d481130d9a0d2c02b80550036011c0f280a5014623dc14f869f03ca3b84139804d13121c6c12c824d018a107a4c4c33109ea1fd247bc29f01ae41cc12681d904060bd470847db814602946d4811300ae0a543ed88f720c91f6e1a58295014602946d486cd0226015c02a898901ae09343ed85911c3e27fc7e447db852a36a400d8273009a270c6fc811713de1f1c27a885d0fb527a624d8e270a5126266d4801b01ae093447f902d08ea04ac6fc838e822736d408948ef884e37e222fc25d03b1044e02b8055014a028c02386cd0226249427281e5039e117c471c29f0542307c6d4906488bf246425989e88227015c02a80a501461b34089829f054236a400d845f01e233b44c485c9205a093232bc0470a291206259853888bf015c05180a502260a846d4829f01ae41cc240842d08bd120602381030901117e22f80a300ae029408982a11b520a7c06b907312ce32ea22fc0a300ae029408982a11b520a7c06b824d03fe217220fc41f201e3f4431f88be8227015c02a80a50146011c366834b096623cc48f83a115aa1bdc182838911c60a6c43f8a651bfa0574028865702260a6c5e5825703ee0b54477845e9797217465d8bcb207538a60ce8d5891c712cc02b86cd008e028c1a58ad5123e015405282951b52006c06b89c3049a045c34582110c82238a56ac59120d23f8456a903e97db2fb41e64e1f82561a7c7a98559049a0a6a6fcc2951b5237e400d4df383c61ca40f64deb925207b2468c057077605a44684de5808e07926f0c0db0775371e05186c49b5305a405c824c9b0f02e471441f7916207da6bdc7e718d11e363c3878c883f107c305900e9ad717d42f789d48d3b095c83984b11ad61a740a04d6b8c9a2a026aec70f073d307e12c80b9183e0572358c1570d61166e29e84b117c23abc6ae859b1cbd35a66f985289acb0e7433d85271275266e29a84cc883f107c4cd4d638b7e1644095878510d1114623c84509a9315dc29c48ab9dce0842233c4671d41107e81183a7083e22aa6a2c67508591f2e148827d0f95182600d80b981721822699c8270a2933b66d583491ddd333e02387d50a2932fe5278de699532864651c521099131de12e875a988b164c2dc4c398fde133c3f64c0d97e231641118cf897e712c426f85ef0a212fb60c4891894e3139c1b5444994e2127c6e343fb88920fea3d8c28b0f612e8e6c9854f140702f405c8a03041520b641d84d3099e20b25cdc4e706e12c6e32085ba85130a244044ad5825a2b544934b178b0613ae174862889cf139c27547bb899e1eea586d0710cf52bd64ab867a95ab12d485d4ad389b625ba54ec83921621d22535ca65053529862e18a60946725d470881e0906b106c41a4a299d860a6a510c4ed09d228f24fcc5c3053527ce170859309bd0de61c18379173519ce6d48672916722cc27749e3899e22aa4f0c64114492776320860093ab0b84535494d9d4a25324e6cfc912cd26b65d18123181926267a98eee8fab040c377463d8faa18f24bdc51505c22374413907292c3164c70645e78bce04a47cf492d8516403a485c9a711673b846dc477585161dd228ec4ed0a3a070244ccfc91385222e20d88b28eaf1d5c44583af11311016087840491ef396c4f148f38c3e18542dc47ff8e1e0d3c4d3455b8c4e18842ad89568c7b1f8c406863d0ffd0c9e02c8327094123be4b08bcb1801078632081e091b716cc6b148a18932144243bc957074121ae25983891e5d21360ff82b50c3e223a413c4b10bea137c2894789804a0f7a31ec63d0f1120865228e809037004c71847fd868e31223fcc7f7099e) (ReplayFast.packedGroup 6 0x1344406460d817208322d4c60d0b511a76325871c830f061c0f140df81be219414388248d231a4454441b7836e0762348cb8703522d4a2e0c69d0d2222442e08ffb0b7e27bc0b08acb1052382c0f682830df21e8c2ba834d10fa0c6c6cd8a111b9221540ff84f1048240b442e8711088e1b822e0cffb0c921c6c2e048918d3a223e7fd871b1efd221e522826e90ff2c8c7f981d890eb14bc428c09b03b120b674684a08507072c35a81e30b1206f414181ba8d6b072c35a459f82ce041c2cf44f9801e13e2400c6c903c51ff60f181ed011e07623f9cee103cd1f6e233834c8f6302e410847a38b7e15bc2ba88910a2a144481884e3071a0bdc1a6804908ce366c5218a0512c11a4634889030f463a423d6c04f0e811e8e3488ffa8f330774750478d91ae07b23c5c1e30f1305cc04780a6836b06d40f1478782e206123b7c1d903cd1da60e790088d231da44148e0b0d223a423b4cacb0ed2366c6b189ee8ed316fc4148e0b14ca27bc4348daa8e3716444f7470792ae2572381ce1103c51bee6cd8e8520d11a7634e8e908df336ac6cd840d081e131474246df8b223dfa193c2dd064d1a7660581a5034e2cba30dc6490c351a462a186490b8618f6142863c8cc3023c730463d84fa1eb230dc64703d918363d18c65045a32422ecc9bf189916a662a8d15046e34e2212c425105a34d22cdc0b9041d150e14287b08a3b12cc28944fb876a1d22240cb6102462f1a198c79103d90af64928fc4815b0af42a184cf0f1a21441628874815702ac0568d0a81c30384193c2e303c737940f141e58b260c9a07dce15073d03860708061014a0e9477282730d9a00b472882ff05d6006c44b8497093212d42428481053e0a8410984fb0d3e365c1ed80fb0662198453e87ea81f7365c030804703ca3b8407d89970ede198453e40fb80c2011c08887eb10c2221c26980fa89f710bc3a28eef1d7e40b2240c0e100c2029477283a5005a006c2428e51096a125c02381e50d9a3b8417582ff090219044fe8887071e11bc7b5811c8903038403080a51dca0e94016801b090a00ec72884b50932125c44b804703ca1b3477082eb013e12042c9829504e23aac10782a9055a3e04773888705aa1ee445a876b17f22ff45fb8b4309af13ec482448181c201840528ee5074a00b400d84851ca212d424b8897008e0794051829b0902247c47981d903820aa47178997049912060708061014a3b941d2802d0036121401d8e5109320bfc36685af0902105475f83dc89030384215441f888e0f72198c061014a0e9477284b7132e04bc30243279c222fb20b8c49f114103ee2198fed0a39038636680e101f6011c0f18327053e0a8411f817101c21b3407d804703c60c9c3c582a1053e1494258853d0c52166c2928503143229140c484c882e300b46378ec300b103ee07081ed0146029402a805701f60a7c150878b047e234419881e5124a1d142d484b5090212d420f821300ae05c402687fd09ad120638381b30901135e70a851d09ae18f22d4c0fb053e0384150823f066224944a84543857a133c3c3451d991a35f45d284fd1ad9135e04f85351ade2e9c6088c8f00d21e22240ca450c35107e25884e513a61e0c6b5433183da028c07080a500aa03ec46882a1047e1b340f2834b0662107c0ec8621056640f465d441f8d9a07b407080fb083e028c052805500ae0a7c15088d103ca3b841a58331047e37bc0c4825d02ba014425a8305096a084c1ba8481110e135c24f8db70af6177c81e8d55171e394c6324481871e11d42b885f10bb1107e07080fb0f160a8414f81ed00aa028c25881e50f06076412f869d12f503ee07d81e48203352c5c8840718d103ee07086cd096a16cc2d680fb1442073c49284c9132503ee07085b50d9a12d40f68055014a028c080852903b218842968e1114d229045088f6d11a227bc07d410181c216b42d986cd096a07b402a817f1bde1c0c080829b17da160a080c0e10b6607b405280551bde05fc3818a610b6a16b43668057014609cc0268575052a352446889e90202006447f85dd113104068088fe113de1f1c080866f0d56201c82487e0864f16b401684b500b20c9c2b7854f14510c9e02c803d103639647088a3d03b213b419340e181c20a8420f834b12650386366848101c20a7c1a5869e89770ed481740e18902038446181ec8903038424081e2892714fc38e900a8903107c28e8c6f0a4a1b347708481053e0384306853310360be4016834b00b2367c72c803d1d86223c0ec8e1509261fd427a869112c9124e1ba89671c82124c3308c8318f6323c6468c910976150a28ec0e10d9a120420f81e30a760a7c40d82f90a3a00b425980591cb200f40ec84e50382384c28b451d8a7a14ec14f82f90a12140c36f8a4513aa183428e907303b213242d44661892606746bf8d7107d6303a249ccd519960fac5e94481883e124c366834b09023dba25ec50b03d9124e20f864706960bd47b78503150d117e4608769075e22b221dc41b116d107e07081ec860316440818641211e059a082c773020a1f4a089c41b0f3103a6213906881c3038414d8057014a028c02a83010542164c60f841f02ba03a46f08112883f055c13881cb1b9639e2089c0550602028c052805701c20a6c60f887f0542164c0ae80f104ba044a1efc82f10720e9c418411383ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a02076c6270e8a09c4076876299970c9c16d49fb85ba0a4c4fd4cbf97522a440d48b5c96ff003c00b8b7e997b0d9c6e24c97950a41a25cfc823213a04525ccc345073909b62c9826c96f3063470648578836215a0c5c18b171d2cce0b384c908f128be06d8f0f0161075e0eb8a2e858f427416348bd97fa06a45dc479b917a1e6a560ccbd1c52319a34bc1890d2d25ae1558b33034e2b023c7c1d912d6232a16fc78f0b0a362c16f854696eb01bc43b418b96f22dd45cf818b17312536542840e87d335446a683e917f51c462b5871101ad20de09d8d8d01a2253223ecf4908fa16c42d584de88b720f422d883697db00bc83b478f9dbe08b21bcc37f06f110661c1878e851f0a3c20c41b780822fb2049c093036d248603989209463011c51843d589320f52002c21d000931fe3208c7e9907079c0d6838918eb0e7c17d442388463b8a639ce8f0272043443d41638ed2058a623c8e50f7130865bf8a72983f38142e78ecd10f51d5e3ab84991c45161611685851b153046457888696ff0c645e542fb900e0bec3a04b41868a0e6a07fc29101fd2a160ab815f1509200e4ff8129024e2d0222ec45d1005012e1a2804a94d33a9409c49ff97d2345c0928b7e816302c420a4557816a16142ab8208835b3ec40d6426d915e09b2428c4e51ffa3a2a0d6c1ad0bb312cc59141ad835a093442881ed05260e9c16e8f471392079c1778961013602e44ff85d882c7058c0b349859aba21d21dac3b50fe9214612781ac8ebf004476d41ad8ebe06b4031478da05a0f5c1ee874503a202ea3afc515139213ec0fb822d074e0a74150825904b6191416e81e705de14bc04d8a688a3b13947458e610c1a3ff205ec20d041602f470c43b58e820ed440341ad8a2a07b43228327035a3ecc48684df0a3906b60d6829d0f1906b63588b1f0276272428a82e10f1a0a840ba875f0266166c0f3810d10f606b412f81d30ddd1e363c685148c7312742cb8ffe8bb33e142eb852f10a200540ca422d8bb208c41168985177108b6116822b179117662ec863918ba08e45db462b8c2e18aa605c1d31595300652a82b6846308bc11482311801086e10d90128df31be4693493581720822472c93511ca3f945e047658eca2b32436c013005e40d2113c22704990afe15f886c97f325ec14f4625821a01da265c49d0c4a132a32ecee70cb924d65fd893518c92e9e5d3882a80bb00f402e48df82b2237c1ce4099873e3a8404c4bf792ae36ca226c44d089e063402847579f1204443ab4bed83ae063a5eec91f07352c9e854839f164d016e009805a97b705d47034bcb812a0e825d3c839076e1d225cec2df04112e5e02885d2972b15ac7a9845494e7006c04a8a728aa7130c2a94b6996d204ea5c6c2e10a8e3b446d94b8b82ea0eea5b9c0d31bed290e52182da96e308f41a741c389ee070a5b5cd6b053d2da606d80b302712d9e3ea85f90c552d0e56a84f8832f095c0cb4b3989d61602593ce6f1b56227a04cc39d0736026483647579c463e2424e8912874f0e9c3ab4b1f82b205440994aef9306036c6cf80b504e12b6e12c825b14d329a4478815c9483290411b8a9b9672066c66d4a41846e27ae0d4819d15b51d965778a410442266c61081a3188d1d7655584bb833a2a6a1d3c4bb0eba0e9c3b245318a62059a04ac09513d51a2e05c868a921b185c48640d981b23e12587c3d707b637047e14aef959a29044de4ae58c56104255acc471842068c55a4ad5826204bc0ae453187e214c2542c0770a3129f66cd8df113a9155e2ab8ee694d30574156859a94a7367c13848c58b9e2312521c621197d290610e823715e606a46884a2981422d5250dc5511c4528165938aef161e2b940c58b1e88b3116441749458c2e25124dfc29f10e336ac4b345559f0240b415982b10aaa3e8a42cc111089d0afe15f845b10b121b6436887092a3254414f479b8f42116c3cd49b9937226fa501c4f9031d1c862e88720928b187c31382da87f73a840c88a6f15ba13140ab815907f6105222cc459106d1c368168f810e19184e3098944937f0644537875307e126f65638c9b034630ca4cdcac704422ad2464cbc50472326a3cec20b05d21c82169c6a505a51e5e14c80e08c27184c64b821d1a1d1cce3998797044223223cbcd0d043a3242399cd5719fe089463243af8f3a1ccc1d787968c57187c313862b05b5264e501820c93133b846cd887492f70a4c070496190ea366c3034227844e3cca27dc4fb105d072681681c907b9250648f892f03ed13ee27d883883572a140d58b5e855706940d58c9282c713b415581630d1522ee32581e2913b22ec44e42339a0e286c250421b928208cc10d8bdc9283300410c8d048bb73ccc2ed902c903f01b440f48f787661d02416c487105923be0098a7691c7238c2af48e9864e376a471c51f0a42292a468c317064210aa1fec7e1057e0ff447487d291830b143e948b79ce61e4245ac4db112109ae037837084d309ac1348a4502be138c6fe48af82be37f2456c9990bde041c72f48a38992294a450c94111452266110823917b5218e6278c351846137462845878b0e218a448c4ad137a05f2432cb0504762a8242ac30500261bca412c8250462086c55a482595e6085c563480d848e3d0c12747a3801e0caa38dc42310751c4604e81688df334a42d18d2c8dc3) (ReplayFast.packedGroup 6 0x9b40f182730146011c3fe85290a5a275c508854284db09b43ba436381e623fc2138fc884db011c49281e3064e09cc05280a300aa015c1e0818900362c6c13685c919d909b602b8055014a028c13983c10036150c508826d0aee0d2c18283630c4a243c429828b1499281e139864103ca298450382768b9303c42e48848963709cc3e5c34b0b7d07962c98b1b0f0a15b42b9834903c9092619380a50146015402b8047020615d418087fd16fa006c0b4824889af31ec6388b5b09ae323a34bcc8507ca2f0a101c2030c710da6123824f20ee098460e8e0684db0294051832702d20904139805500ae0da40f1877504da39f21b4c273014a1b240ed82f31c12185c3e58b191ffd09b600d82410aee299c136856f0d2e035c2508e0706c60da42384be783c639e4704903096fb03cc40f49218c3e185c1f8892091eb192414b88f48b7b19042de4a2b9c1620a453049458962138439748ef91de0c12465c945081913862708a2a8367006400881b311952bce1a289e494eb048c3b9486789623fbc7fc8a3d10cd277e2728e61014e05dc0f149b789c612cc1c48512879712cc784407b80f6329c688819d189501ee6888c4b00f606a4579407b879601ec0e58cdd038a1a345be43cb9896344c1e581a719f91a3653a8daf0dfa106203dc9df1a72312c5be80271a2212a46848af31e06078c402890319fa01ec1e58cdd1a0a07dc68989b707060204341407b9a122bcc01e89df17ce2df43468c4b1a2212a44988d0503ee0be4091809f00f5277e4ef8d0915e5277e69c89df005639240528dc69a7309341098b7d0d1a34446258d0915e600f473c8e49031e078c24a849b013e011c4bd90850a22344c1c18e7e9a1334440d48c4a97eb164c58d48a5852e078a346c06900ce1a3468448999b9210c2346c8c719b90f2e62583cb1a2200b402c803d033a329a1e5c9df013e011c68880a3014a03846258b7d03b6341425480270cc626dc3438667096624bc66e8067136a0f2c1ba82d717cd198e10983b903ed0b1605188a48103019c34686630e023c7c04082c506c9213e0b3872f1d5204f210dc21b1132213c5fa4205882e08144b34d2d9222345e0b9805700aa0eea5f9cd9f10192b6e71b841091c3185c4704a3585423f1c14f49ad9206209e7f690268f470bf417f84950f45181e5f986068807100c0ae47e9838206ec24d84e905c60f32317c6270c5e420c41390548fa316d452345bb8c8e16ea21bc4370fa21fa24c9cacd0daa1f5c09487728a3b147449ec25910a1234e16e802f06a522e656d899290a704ec4d687728e4b14e417e448d82ae05d4099803b02be055c0ba82dd0a1e034424645bb8b7614fc2c6858f14311bce73682b68d47138c45c410d805e05dc16e88530d890346178802f05ba034435188d305321c940978ea5021a044452e803f08663f8449e86270de51c9635180d102ee0b7425b8ee506961a8c16e80d102ee12dc7728139005e3bdc46986cd0532084c01786f70e4a3fec51a47258e4a375c21c8a5902063cda51ac047013e276c1c38847146a2022469c0d11db91a8e01780d107f705dc46940d185e2076c0bb82dd008e05a406880b7016a02440518e4b07f60a7435185b5084e1d9449548539b1a018a351c02f1e1e36ac14e885301b50abe35182af09da13a439b4d0f9ff6054a686c2991ff5212e3b287b890870a5c070452b8a560e821d5c04713b509e6023886f008e09e442583ab1085258e2c88962993b21cc59c4bfb80c21702599c46f027523062068b330de519ce0ac88c0888b18ac339840d150a03ac222492184be0642298c25d04be05744908530965f10cc597469b8d56220434d8842971f05cc09c80d101a63072524cc9d0fd526b65248ef1135929265fd8b8f024a354241cc92711e628544e747218c823fd439089ce905f105c7fd8a4913dd0ec641783b11071300681889d3180124460b98910993b1fd41d888069927095c4c948479afa211c5d2459b8d621a8c27bc6b109ed096612c859b02b929262c88926922725e481889128807100c52449158dde11cc2008914983b3bdc56a473392ce1ccc3dc490f88ea23fc23d47a79cc21e9c35148f1991a14d46474847991a101c6b6480f895a211a347c68f117d112e039844b11e113b603888f109da243a0adc15b02b2324a07dc0fb131119d633a8dc88f7b3f6440787bc8b3f17bc2fa859e943b28746898c9d04463072649c0bb19251ebe16a81f70f5d342e40584650ee51ebe71087ae99ff3e04409847487930f245564cdb896a0c4a298c4e70a61335e0ed87791d1525ae4b58da08897112c1b84c9394920ba453b41ef892a07ba52dc1d314b5166e03882a91efa166a61cc62b0829183605c860c9337266c10e823715e516162c2892a925f21444e9460d8c1a0ba449746e19872134c370477b8fce1dec6bd4bf39cde076443a900c973b187c30a8bf28fd31fa421b4847908e32642558c9a908f12a425384a51939001626d80048bc3178474c43ab8756211a587c0a7011e078a4edc7f51126201a3f4cc930332335a1a1c7e906860ce46a3474d82de05b43a648c182be030c04a425b9ba2096c1a741098936062477a81c102111f7e3b988c110151f7634f89da81b32c3c06c47cf8e66366447247c1862a1b9a073c7dd0f821f7c07387ce925f2e744974763864e)) (q (ReplayFast.packedGroup 6 0x1b341a582f103b60b7405280a300aa015c023825309d640746d18a59070e006c0b4885284a701dc01b80e1069612d436682dd014a028c02a8057008e0cbc43b81f1026e276c124c38717b60ab20f8c03701c2076c73c8f0312f60a5c0f74137813e06746698cc519422db46638535077901de25a803701c21b341a582f103b60b7405280a300ae011c4db86f7203a13ac03b813710a6090c0864137808e26dc1a586cd00ae024e4f78c971ff501de4e9892f047e147201bc093006e01dc36682611a41036e01389b480ef00dc03b80930d9a32aa01bc077012600dc09b80f9060e036c05280a300aa015c0f88249203a32b41c9803709ca024c03b8cb501f2011c1a584b31962274c13389e31eb107c66528c23196a2d941838047013e327c03384b3136e09a480e8cad06f60e4c73f87c503e21baa09bc077012625f401b80db01260cbc09b8253008e26da129c09f19ea0dec1294137860e00dc04980a50146015402b8047013e0cbc09b84e5064e092480e834b09662c8c288837504ce0c2c0ce8c511082278c266430b9a5234d41c98a0884cf20a40f0424989ca01d42778e151166006c770838b01763de209bc093026e30d40ce8ce2826f01dc0fd82a501b601dc0528047026e0acc3e9403780ee024c4a386cd0696036c03b8093014a028c02a8057065e00dc67c8ca5033a30f201bc97d0706027c133824900ce00dc65a8c230a6a129425c8e7f004e08140fa8ad2806f019c01b830b18b2009c06e835703e62b4a185c53519721062133cd21195609860ce8c4e8493027c12480f9196a327c6588535188632b403a801b02d202ec5e783e5195d092604f824913da316469a826104261b14606426193da037473480650cfe006c35980bb0c4634c2124c19d12da315461a824900ea006c0b480bb176e0f94629420589b6370c6ea410b8a6a316206dc6cd01260294051805500ae011c06d826102160dd42ec8b808217036c03b809300aa015c197810b0409094e12983930d75081605180a5013e0812130c9b300ea1822102c97112fa02e400d806500ea251c102824918b10816013807d0cbe19a43598705040a32d469082531a5108160ce89a31959042e1a580db00ae015405180a501260c9c05c801b00e201d42728077008e12cc4e98b2312f240b44658b7d148a1e141028c3a81b701dc049805500ae0cbc06d810b069625f425980a5014625c413090bb10c5098605c801b00ca12cc04f802704c232d46558cb1097201f473f865f04261acc3ee8e41195e0fe41858393217632b2130c4b3033a338c69084dd217634a2085c37501b6015c48040db80ee024c06d8947070625f206dc05700aa028c05280770216084c0238327017204dc06d815711ce1d6c7d3822c81b7084c15b8fa701b608b209bc6150c420bcc3fe410b812601dc05280a300aa015c04f82670172006c0328261021627c404f82670172006c0328261026e29a41c38624826f011c04f87f712fa14d409b426781f225b40ce89ec84c335045c48e7f18b5042e0858b87026f037462c410b92fa04dc73f807d186a19a4382841880ef3c140528055008e01dc49281cb050624c440f86b505e639e413082670c2a126c39b869880ef01dc049809f02160d4c1ba834b1ff6345466f8b831a6a34dc62a8067004e416c26d8e7f12de0b0c74c435380aa37bc05180470d9a09b61d089da8217042c03b8f0501260294051805500ae011c5f381db06961b34259869f05961454289826d09c622bc0ae8ea506a6259c33b435392ce1dc468a42cb86960e344b38e07055b27c4429426d91ce3862085c055032a13146cd80771e0a024c05280a300ae0d2c085801902d202e47f082ad008e3d1c1c6896710a5042e085805700aa028c0528f0500ee06541a584c5093a366c023801b04da3d1c1c6814111fe381c83b89cd06a6214a136c05700aa028c05280931e0a01dc0c78195069612741368d87055b3fec68a8d3719be31545c1871319ed09b6049810b00ae01540518f0500ee063c0ca834b092a27a46cd8def0c2a396c7fd84451a2a315467b821d04d9042e02b8055014602940498f0500ee063c0ca834b093a12540ed89e91b3637bc023864d07b2042c00d85dd088a270a085c1690172042c7fd82450c6909b6049809f06961b344b38b831a6a315466f865100ce1c941ba8e7e80ef3c1405280a300aa015c03b849d032a0f04136856f06d1092662d8b53189e31440f2c535188501de136804700aa02946f7805703ca1b240f1892504923c14051807720ee27c412280b90036243c1568593091201448168ced05961cbc4f788528597185465b42ad8172361c1088615055a1d544e1407784da1b2402389251e0a0294051805500ae29a41dd816900ee272c1238369115501de78281691d4a12dc03b85771c7109b60f287b884933c143208a610c3e169c3dc41e580aa029478280a300ae084c36486c503ca19041a58a2a83cb084c0498d1705961dac5f4409384e6024c36482911011024e73e8273014a028c02a8047064e078c049864103ca1d5413b85a70206163450382490ffa02e445082108127078c2e481cf04da3a9c02b8055014602941368a4d064e09cc049801b02d202e4122409380ae0154052826d03c617240e78a4d04e6024c50887ca949b09cc13b859315de0eec16a81fa8b93) (ReplayFast.packedGroup 6 0x294051805703b63bfc113416f92561f7425f885e81cb00dc72884951bf600b406380470d5a104c20a8797082e3c3c49580a3061e0382063c0c7006e0394023828b10dd039601b8047018e0394148886081cb09cc36440c7809a011c01b80c7061621bc1a9816f083a39d433786ab120e01340238037018e0c2c437835302de107473a866f0d5619ac36d80e51152424471a4353806e011c185886f009a05bc06383631cea19bc35589071109031e06388808617011c01b8f8306160d8c215835286c7418c20e80c686a734d44ca8d1e8617011c01b830b1256076c14c82930862365c78186e101fa3342185c0cd006e028c7c1830b06a62fc44ca8bea86a7084c0bb82dd07710c2e10981e5008e00dc185808901460c3e0ed8649042605dc16e80470d92210c30685e90b6a07da185c4311b2e1b8460743078966387206dc99d0d7a036a156cc1b060e2abc5e4802d033a2f5c01e82ad00bd0c1e7bd8c1a85d33a5c6ea42cb81422412156cc1b005a00dc5e4819d1c762f5a13cc383150509b6190812a84d32fc40128b8684c31d241d6883084b304ec3b940cb9b621acc01a839301960c3a129c5191871092630b861f0c4e213a0f8c1ed03c614940ec41bd808e21bc13c860a826f261c40540eb96be2dec5c8867d174102e63fa874107521fea049c37d1bba01a4793407d960a0894574407784be24840ed829e80cb330c3fe405785ba09a202acb7313e100de01b80e103b6028c02a805706961b34032837500fa04dc04984f509de02e414e8077123e03aa05cc0b906ea038416e80a501460eac1d0852711be1884081815d056e12343ef8cba8127011c4db8092826f1b3403283750146011c09b84b31fe603aa09bc037069603844bd81e500aa1b34032807d01720dd40ed80a50146015c27a81bd01d6189c65e813683cb038416e80a501460ee20dec34b00ca01f41ba8d1708e6214a09bc04710e60c12075c04704d902e61ba80e105e2076c16e80a50146011c6f78e791e060e847a3853109e901f601b80e11a1a01f2049d01d13b501f601b80e106961b34049806506ea00dc070834b0d9a0bc416e80a50146011c14e8077123e0e84040866307bd01de02b806506ea368a032c03701c20d2c36682f103b60b74051805500ae0cbc032807700fa024c0c7829d017241a42c8812b0fba3f840ab80eb0b72153425a8869060a23045968e2b06c502e601b805506960cbc02b806500ee27bc03e4093852e312203ec0e10d9a0bc40ed82dd014a028c0238093096601f46f788dd1e0631dc54086ef10a5024e6328c8d16b6011c04f8c8f11e2179c3fb84d7070e322a03ec047096626dc80e861d13a624bc49e860c80ef019401b80e106961b340ed82dd014a028c02a8057013e0cbc4bd8299031e01f40f8901d05963fec26b861d04c200dc07081db00aa25ec0c782f105ba011c03b407d806e038414c806506963fec646407793a6139405c8a4280cb00dc070834b0d9a076c16e80a50146015402b832f01260194109897b0532063c7fd8d531ace33445d2807d05da39a46bf80771af901f604f867f0d0e1acc3338dcd01b60fdc1308cee80cb00dc07082dd05e2028c052807d00ca04dc040c547117101f60518065012600dc07082f105ba02941dc8629117206f2032c093006e03841a586cd05e2076c16e80a50146015402b8047013e0cbc3138def0102079414b869f1b8a259c0328d531ace33445d2802700fa197c33386b30d0e29e41768391193a35fa0f2c081014a024c01b80e106960b74051829d123e2e8c1dc81bd8fce1ee2040c093006e03841a581db013e084c14c80b91ff6354c6be884720b62e9473484ef004e1a0c0408cee817312cc3c1409380ae015405180a5006e03840ed834b03ca06f404982530d9a092434f829d0172188471584e90e6e08f4717818f1ff61dcc0ce8e4e849303840ed82dd014a028c023826112f6096433187bb107502e60f2824900ae015405180a5006e03840ed834b037a024c12982cb0d9a0bc416e869f053a063c1568a4f049a128405c89690d150b2e17a83aa855b015c02a80a3014a00dc07082dd03b6024c130826981a227c2130cc1316fa239c450881084a7038417882dd0f2e0a5c48f88f30b7222e440a8c1311ce0ad2124c6cd0696028c80e83a1123e07c2049c1e5037a00dc070834b05e20b7405280a3012607c43cb891f117204de33187b8812707940de803701c20d2c3668057012604dc3cb82970f9e1ee209bc1bd0d9a0d2c01b80e105ba0294051805500ae04dc4a68a8501760574028c05107b904de023803701c207943fc805706961b3404981db05ba02940518055065e0b2c09b8f0312f6095c39941bd806e038424f81db00ae015417880470d9a07941a58499150e07c480e82e9049206f416e85511196259c24e8e79014a028c19787f9059604da124c8e7090d07c601b80e106960b7405280a300aa015c0238ffb04921fe20f2c03701c20d2c36682f103b60b7402381e503e213ac2a6843913dd07c60f284b5006e03841a586cd03b6028c02a805703e213bc4f78ffb0d3e41a42c8851906c60c120f8c4b500ae0c1401b86cd03ca0d2c4f78ffb20d216442068fc90f2e055c4bc886883cb01dc01b80e106961b340ed809f065e094c27781f1033a334c6628b6d03ca331a129c03701c2))) (q (q (ReplayFast.packedGroup 6 0xc9c2a8459b864e18a22a3c3270a8d02ee19380ba890b0c9c2424429864e10a21e6c327079905a6193816882cf0c9c0b3415d864e05722cbc1d320e116161938a5e8aef269453e4403864e100a2a2c2410d850b0616084cc8a630bcc2da86048a4f3a84836867a8a3b13145bc409d864e3c8c04e86c48a33087c11082ac8a27363c1a844ff864e05640e687a689ef018c26644f5864e2c5a275c32710cd13a610e8dde89bb01342e044cd917a2a8c266803717722ff40ce8bd109af00f40168058899b22f45518bb917fa06744d48bd0837f0c9c0df4215845208541158bb4898700dc81b44b782ea0a6a1abc5ed137501d61c3807483e725bc0f9835689573934292863904a912367508b0c891300f44e080371c8d121e3238728812b02541ce44498a9e1c5a222c62b08a9104e2098bff169e04a460b443981c20bbc3a8442f838a1992212cff520d5108629a80a10bfd10761518e148827104c09381231755104e5c981251ab510360918bab0bc62eb2204c17502651016092879287d300dc02c43df871a04ec3bb43d585de37d4021436585de37d41e0434f8e1e0d3c70a400b8bc612ac26d83650dfa36bc34a854500150f161c387fe81f703ec0f3431984ba29ba16ecb1f0b35010e1e0804301720f147d9810c808705dc0ed82dd0172010c14b838d0631010e1e2817705e2076c16e838d053a00dc73680a700860f543dc4043806e029c046834d10a60bdc750804312cd0f5602385eb09660d144898b391a8a07da1e2c38d0526076c0bb82dd06320f06023836781461faa18cc03714ba39b45378992854f12846f384df0c0503ae1c1800596be0ef41ba837f175200145d080758e460c1400880130891001603a8b4d077a0dd41538bb1000a0f945d240059b4600b454984b5078a00a4256827f01ea2e1c2da8b91148e2dec07580050546242c5bb42a780ea0fac5a6407586fe2ea41de8375005e399c80d82d717621c8c5d0807516f62e440028b770ffe36e4770834507c62e92002c4ad000901d61de8375016a02e4153807500360c6445942a786ea13cc1de837f1752125c7ce823d017202d41e090470932248c56a836708e220bc7fa8f5f0b4e0a9c5d243679f020d9c5f940b993b6011c05c43c180de02541b743bd8706309a1dcc49f07a90eb604d86068753165c815438b80821b920ebc04103ad0c2601b908680ab011c02a40f982fe03e4321830886d7084c4a04369919a2132171c2e314650b86170878c86c705d4639435f8b2e2e321a9c4b50ba90c3e32188ac861705646b242bd896235aa154c8230bf90a2e250835f0841089e0138890837f207c0df41c986e22dd41b541bd837a348419a8b00837b0ccc1a08af681ab07b402ac055037a072415485bf044e274c01b8f2b0bb2421477283a5014a21ec70d828b01aa240c116842485530aa40e44227839200dc272822700aa07240de82bd01c200dc2df89ac857b072401b84e50cc23cac0de82bd02e63bb4070824f01a62b5401d805e857b07240de828b806e3cac0708ee5074a029412780d510f50726259828b09ca19842ec8055037a274c3c1830f107207242f985f913aa0c2c14f41c993a606f448682bd00e23bec2ec89d3037a243415e8075183e015441c830f19ae01c451a828b003215ac0e489bf207a0fa215ec055037a274c2ec8839061e0a2c76d887b03b60af414f430f80aa1702145c9df03b60a2c02a829b0b810a2e1458f2b09ca398c187908502ee076c49e430f8bb20a2c2868a7b206e078c79584e5039e072c44382710542190453285d110f60064316430b82ee029a154c0e109ca00dc113c1db1dfd015611381db00aa0c2c0e5903d05522b32185c22705c6073c0e5828b055217441858a3b15950c2e11381db05160aa47368a3503962b2a16dc0f1053d0aa601b82271dca21ec1d280a503b6038414581cb039e023c1718055037a035412782a9165a0b6c49b8a7e85b72fd451642a9837a00dc1138ee510f60a2c2e881cb039e046c01b805712ba26141c589dd0865035606a8247055212da145c4b313a5089e4ef84e5006e3bfa0e1c80313fe2e140918bee80ab13940b981c31e56089c20281bf1d163984707815d0022005470d8ed71c2e260c66781ff08120152113c22702e613947764227837a070c0ed85f90f1200dc0708a508387070c0b984e50a2a05c48188eed011e05cc053838b006e0e7c77283a5086610ac6fd887b1416258c01584f6838705cc0e184e51cc6029a0e1c0370ebe1394215822702e6005404680ef0385089e01b805e837b06f425884e51cc63cac4e985ef0bea089c27f810710ee015a113cf2b1332153c0e78850837b12c427289d3037a089c14581cf03b62daa145c2270962274c0de8a47125d089e11384b113a606f42fa85ef1e5613944cc816705b613fc26185c111da10ba113c4b113a617d436381cf03c506f62ba84b10c8213942f78b9f125e06fc00c8d93114a42140f1416f93ce226a072c5ef173d031e25989b70e0d028e7d7880680af00dc0238e5100ae028c4308291104d028e02b8037005a031c05188971e75028e01b8f1500ae16fc20b80c70b2232dc32486331ca21264023804d037a0314127858480af00dc01680c700ae03bc02f4057806e394424a8dfb092e3c5401680c7008e03942ce85911ee63fb4207816f17f2) (ReplayFast.packedGroup 6 0x1ec4116464d85e219321ffcea10fad0cae11a8237055909fe1a28e77068a0cac13f83ff1aea1b5c75a8b2a8daf06a464443ff868a0cea195c34507fe1e8a09ac17302690bf679784951e7909fe1a2827f05fa0bfc19d901b0c1e008424a800f06560ffc36b86e316b22af46438383014214d443c80470e9d1b5e1a282ff001e0bf424a832b07fe406c3078021067609fc36b86e38e0606a429a819d151a2a943718ad107060c3445a8ae08e0703ac5d08c09165235dc050823b033603746668067061a33aa36bcabd0682321a367ca6b05411b06360838d01c21f5a360c389071a140c284879b1c0a217429e853b159a132c36684a11952166430f8fc287ab00dc1ea46b7976e2fc435b8aa1005a06745e7803d0d82017a35bc6b717e11b0636086b715411b0601680371c7626345e746b783522eda26bc04709ad18c62fa81668bef1b5c1c986c10d6d164e03182ac8ad315a415645798426018c0fb42318af208c44324579956e287c54c41b9871212cc4db84e10649045e42e82d5022e1b3c25081b91d1915165fa827689ff09cc46b80a303d9036674d80d9121913c62f885f702cd061e0078015030e3a0225bc0370b8111b684e85c8881325246ce43a38af2350a1b6c1a118650cc6641864914a10c3e84581e68613397402487768483399c017854f0a8a09042378716825704ac2a68fc884c3259c0a941d99e2a16fa0dfc261105502f611f854f03b20bbc0ed80bd052e3a7205ec23f0a9e389405e829d0c6206fa0ecc23f054208fc2a785730b5a1904184825703c6384404785c303b2174480a87e88613083405e801902c50b1616285c0837707340dd4207882e21c20f4c1e90bde036419281e70bde17d406c8167064a14bc17d40d981b2081c2fd81e91b1a189c3518db3074d081e0f485fb1b1a04ec06c85490c4e29ec0a08d951dae081c70a876e840f17ec2a485ef0e1207a46c680d90c4e0e8c17d41e98bf6363409d830919b507263fe87cf03c503662a4862709621404187862b0a02142c25885ef0bf6042421681c91eba11b406c815110ed072602381c911aa14e410341098ae604242f781e90a02427419241e9821217bc2fd864103d2059c50a82dd9f6204ea0f4c1090bf615b42b985751c22079c0b98ff30ffe2cca0dacda300263d3a097c1cf1c5504262b685730aea190408485d11d3e04bc2da85ab0e26238c708876903ce260c0b982dc825f042476b85751d3e17440978d9513061da4532412f821215b408785d10ae61024707812f0c0e384472681e8825f042408784091d3e15cc3c281b52139042609781090ae615b446b8dea825f0cc4084812f1666170401b81468663042432085750ae615b446b812f027617c438187128263025c0f1412f8212235c09790551b1a336c1848330825f04bc320846f0be2059c85780b8825f263c3208de30ae615d430f86270b22427474d859308de04bc0988f231306143c0af84ff09e20db463780910769052e14d81890ff9042608481e30296078c0ba85750b5a19040b385f10ffe04ea084c5ad0ada15cc2ba86411c22059c1e685f10276263c4c18109096e1ffe0178b688297188485781830171001e003814a8ff71d043f583b7100d1fe602281948fab081c2858a168fa72acc80d830320a20e3a3e7c6bd053d1f2e20b85bf1fd91f162a583248f77095c72b47b1810207da3bac3451d111c2625885f50a0a041c250463d887e100a051c0a3006e26a40518709006e09cc0b08cb3086610ac84d8f3b0c791c2673e80a304e600dc3ba8593005a1c22051c2731596028c0b9879d8f3a2c3a3d3c515139215d4406479d83b639b42fe451d8dca1022051c1730f16029c0458df504e6235c0238acb0716125424e80a30fd602e417b851d0b062014481479396060e0c544478d9fd634ba3c4c9751ca900fe01f8bca8f0705cc01b8b0e8eef006c1e9895a8ebf292c2f546979212010a1f0c69707c20fbc5df42a79d36132415341c383861dca3adc34b1a011d563aa897c8eb31d640cc81a719b11d563aa8199034e2dba3accc99034230c23aacb5f03422d42385c60f091e00dc1e080371dca0e940488f090d9a00b424c867b0e16006c1ee86271b750c9e59f8b3d033a2d3218cc32706310a9e19382a688730c9c21c4751864e1ec2124c32704911cbe19389f084cf0c9c1334723864e23ba157c327055d1c86193881e8e270c9c42742c5864e0b12388c32712890b7619382dc8ddf0c9c42a46e5864e2e3a36dc3270e41020619380808d8f0c9c60e46c5864e2452361c3271671167e193859e8d7b0c9c52d46bb864e24d20efc32703bd1a66193879c88fb0c9c23e468b864e1c420b1c32702c519f61938a1a8cef0c9c5a1466f864e2d9a335c32715a90dae193836a8cc70c9c521430f864e0c3a1a9c32706a519861938a768c6b0c9c5cd4301864e0c02319c327173918c61938a2089cf0c9c273462d864e1f52314c32714e118761938d3286ef0c9c1bb41e1864e0782306c32711b5182e1938be08c130c9c52b4607864e28f22ffc327147517f61938a6e8bdb0c9c4cc45eb864e26c2022c3270089179e1938a128bbb0c9c51845d9864e1d620a0c32702810036193800c820f0c9c0834325864e0c922eac3270e5d137e19384de8b930c9c377450f864e143a2dcc3270d89169e19386308aa3)) (q (ReplayFast.packedGroup 6 0x17a45d1836a821b0e841e0809103b60d947728eb1074a011c3708fed055e0a4c08683950f7210c46a98c8d046a303a157cfed008e1b8404f829d04261c2c6778ba5191a019c524837501ba0abc6be439586ca076c1e0848d01220bc40bb82930e8a03c42ce8081072a1ab21d0c36507821b3480e42af808e1b344db901c84bb3a8456e83a0821b0a4c0bb802f11a604346cf86c684b31ad40e581e3091221f412e825f04ae0bc41778721055e2042092c0c508ae049412c439d82761012133c39b012a02d42ad41fb80ae285a05fc6e7073a15342a7867280b307ec133834b017e0d1c01b802d00b200ec01e80e907610fbe3b584cc876327bc65d40bf8762099c1a3834b006e00b41f48015002e00ec01e843912ce103c53683dd017e10fc27c8ac107de13321f4c02d029d0ec6133834b005a32ec1b1c03d029d07ee1338037005a016401e81fa869303241d7431f86b61b9a133c6cd00c2011c1338f15063e018401682ff04ce0e9409d8387012a015a18fc4cd0ed6093c3cb8fed0dc21c2c6a94267932e3c5401682eb05fe1a9c18184990d9a017c00a803b007219ac0308efb017e04441c787d3119e196c21589ef026e354210cc4cd19e608bc10c8c3e835b00bc500414f87d2017a072ce0902a2191408e81e70a5e039464184b10bde17b40a782bd1996167c770414f89ca138c04c852881cb079c08e864501ca139427189f312c103960f38645029e12c4072414f823a079c40285bf0ca2079c770834915950476021811d0a1a0e9a08ec31f023a38240a7804302a2079c43f850504ce19140d685ef173e0d8c3138e110a9a15c448180db085a10541a48c0a86c71914704815103ce21fc28281ad0bde2e7c665842d12a90c7e0218a1684cf010c08e86451c12053c0a8841703ce099c25885bf1905099e20b887f0a0a099c64185ef063e332c4b3431f882e38444b3854d15c90476021831f023a14141d3431f863e079a08ec3a703ce074c0e586450a1a0d8c2508de70a8e161400a801707620bbc3008e21023a01121d8c64503ce074c1b182650c010d8e2cd81408087010c842431f8c8a130426282df07e23d1c0ed81d1142e320c17b89cb211a0bbc54e85b90dad0476234846f02390c2e2da8dd285bf17bc31842bf82762aa43ca41f183e20b7c1d8830b0a760c7c1a684670c3e0afa18fc2df1f6207c41d8830b0a7a140c18f837509660c1c19783cb091203845438e3306c625644b38472861712cc0b890311ff214447f78467069a0384178830b0e61119e2ff842c857f0c7c0178307057e018c7878f9d10b204dc30987b8857f0b7c7d8831f03e212cc15f84670ec6186c6414467805e0c1c46a846703c61b040e881790e5d119e27c81dd05de1a2a15fc23d07620b7c7d8831f03e20dd42598307065e1d5c42c82bf08ce162c1a68967091203841b18473826e1a4a233c76305e207b215fc4b3057e3fe47f785ff19050afe1a5830710b2084c259853b0a7a23b4371829908ce1ad445187d7159a0afc405446790b204dc3d68a0487630b7c7d8831f03e200bc25983b10a0614ec29e88c30c56332c517823d082230e42d38e371ea628646548b7112b239140f1851b053d10460a7815f1b221cba1d8c31f005e12cc18389d3150a03a464141f185be3ec401784b3060e0d1418f81f110660c6c1d888c30b22274c0b88a8515b50ec61d8853d0c990ec618f802f09660ec42818c828763144431584a10a7615441dc84111b2215aa0f8cfb1063e0d141a384b30762140c29e81f1061a11ca18fc2430bb107c61d8853b05be3ec429e867d0a060d141a3802f09660c7c1a2830708ce078c36081f1213e176449982a0863f07743cc82ef096e0c5c18f8a690d1512de250859b08e72a1c13043b185be0d14259830713a605c481885111c46119c6b481e686171e5c4fd42df806e011c0968657096639b41ea805502e23fe47f787fd0f06244c71b87db0bfe067a03cc0790ee506ce00c81b3041d0996285850d0a0a037c2fc85fb035b289464140df8bf217ec16f8a510bf616fc06f84e305be141424f84970e0e3f5a06fc2df01aa42142fd81ad092a143406f862d1205037e02386e90b3a365c2d480df04ca091a06fc3b101bd09962ce82650b820b1479e830b1fad06b606a908508e6421406a85fb035911ce52286e885bf12dc84280d50bf60b7c282850d13c210b4337854485bf00dc02380d509fe17e42398f47096626dc83e8e6d0ba61b1439141ad8c5a151206ac38d035a17ec06a87cb01b506b62fd80d50b7e17cc25b81ac81ab17e42fd80d5215610cc2fd85f30bf2035485582df035a00dc73689b720fa1b1216fc5fb0bf2035485582df14a23ecc69642df8be617ec64140d58e26235c21685f301aa17ec4eb8bf505be17cc74f87a685bf17e42fd82df0f711c4e26e8fb31b0917ce38985010a0e17cc192862b11d210b2389c0db0a02141c2f983250c5623a44b346518396262226ec76b00c61ada1ccc0630ed60e6435b40db98aa137457e802d01b638ec61643338e060e9a06dc33300aa337c26e8afd1706194462a8037013e3cbc43583751a4e036c1c880568667137457e8037008e34d469b85350fda0ccc3668d1e80fb01f455b4709816a08f476e4703936e41f41cd45458a8a240a1dec3bd1b0102fe05f8fdc8dc73bbc4d046d78426) (ReplayFast.packedGroup 6 0xf54260838d091a01dc84184b70982143401b8055008e39b40f187fd1c3200742e78de7134a06240a5834d053e105c18080650ee6039c81c848280cb11743b9401d808e123403b908300aa1ff40f184c10a0a143425b801d0d9e0a7c032818909420ea417b8f5289831234260805500ee12dc26484cb14ce3ec403244cb85422774031865d05770aec1f744c9808e3d1c264848c8983011c7a3848d05360a7c26084c98966379a260c48d008e272403b805513ba1974259886d060901960238064896f00dc1ea878a80cb271c03244a3806e4112246c037091a1a5c3c1448d8966011c1ea80371cda128c246848318022172251c475008e145401b8107808e12cc4db838d020d12360238515006e115c3cd84b3136e041e736891280ef12342f785fb0bea00dc02a804700ee0d3408389b7094618bc303895d096d128e28288230f3e0f541504077891a02f42f785f5096216d425180770a0a0504247854d05420a7421681db1c9501de0238076894716d424685fb0bde17d4258803700aa011c251862f13921a8c38384b780860722251c5b5017a17bc2fa84b10a0a123c14e9037152d123e0818ccb085912362588047091a40c40b8860d0af5123602384ea8913259c06d41ab8356069c0d28a92800b00145d740b5816a3b721ddc3bb0f65016e02d889c890b2a6c4de422384462baa239c1090f19036606c8109124d118e0e88ea084432a9c0d48bc0801708840054461830e383222acd7320d500fe320803e87ab0f54086444b895a375218cc15706310ee6273844a85fb16541dc41bb868e0bf2036c06d037510f625a8fde8873090c0318f5503d216d42168f07053a19146f18f0b1dde0d14041436b988a0daa1fec4f90d150da62ef83fc866b16241b440c7808e031a065c335019510563ac8946880b1b9470743f78932132a1e3c53d0a7615441ee83f70cc10e8e4eb85ba86db0e8c1e381a706d9068635b8405034e06845d94405978a06645ea44018a921f121fcc4b11e96145c388881887ef10f41f8c40106490f963a8824c878f347464d43bb80f21cd21d8c1cf038217340b3405380a61d1a1d0c485029d042e0858c5a863f00bc39743119a42168c69242a99206036a0fdc49b09ce174a0ecc2850d6d05ee13f85650b8104d629d83250992138203bc0770c3903be366853880bf12d43e8405d9f6607c202dc46308c100fe2b98b9e805328e427c895a803b190450a816680030074010805d000202fc786834b00520bfc1c389d7007e25742b2839a807f017402f8021000202fc78689d70f220d2c0fd402980be008400080bf06963c3402e801d1e12183c24a849713ae272c1548029071e1e4401f835903f500fe307834b0f3607ec02d8017007d016e539813500b500a60778029004e2d2a077cb5d004a2f0a02fc02100020f2c05f4001882e017401080ef0b7e007400086f7096a382c02f83471b460e240bd83e10a9a23ea0bdc981078e274c64b4001882e017401080ef0b7e12d402f83bb068e0ec425c832f0002168420283e5094a14d42a684d512521bd4359831107ee222a077c05d082e0764010405f80ba00a435b8027034e2d3202ec02100021684077831f00be01741978347017e05ec1f28027168e2d345a28b4f12e60fe41d043e580020eec1f8840507620fe425283a18a6a12e4369831082f70c7c05f80ef00520f941f840bf969200a43d5405d863e03bc02e8021003a3c5472882ff123e12540fd902912ba015c1ae888308aa3cf202fc021003a0e8402f802100ba26dc259831f01de1e5c00e8037068e05ec05f8bdc8743008402e89b7063e03bc3cb801d12ee0bac01b817b953a42040bd83e10f550c7e385802081df008438580ee85f301840adc10d01c103be01086cd01dd04ae16a805881df008400e812b20d203bc0a7412b80421e5c0ad812b11e60be40b3864901c2008217cc15b00ba008417c80370cf607ea17cc02102b60be430b86610b1a0f5c42187970256373c02e85a100b60cbc18f851509f6007418284a313a21c6450e84b90a6a135437a86b31b5a0e441d3431f85ea2a1c18f8d07153a0ebc22f80cf0ad1015e33d8056864f0d1c79e42f980421e5c0ad812b124e16444ba86410cc20f5c17c8eb5006e206a17cc641142a27f2095c6070b5a21a436e85cf025623120adc05d004200743138619123e12d478a854d0dba00dc708895703d610e417c82ef1fc2056a02ec0210f2e01741d0851f064e119c48f882310d10cde25a854f1c990c9e01088430f2e017471383370052009c193433780420e842918415066e0ec220ac3470cf10cde1f8802107760e84421879700ba389c299801d0b4212e420a8bb308ce247c3d584b5066e0c1431183e10d660e3437a8405094a1352233c047091d1056010802507ca1c2c5ad440596c200945e343a18c8e0e8429f43f1977e00945ac43bb978a00945af43b196ae00945dd43a1804200741cac047091e12cc3cb83050966191c44a85030bb22a1a02ec0470c8e125424e85210b1e01742b28929091e14e428589f680bb01742b2891886cb004400a8983077509ae836853e81e724ec31a826b01e60572194c329084e0cb2157c7e3008e1ce20f2c7f7008e1cf20b0c76b0b2504361b2810d0f2e0e941e0809105e205dc3dc82af02c20792157c70b06c907963cb884303ca)))) (q (q (q (ReplayFast.packedGroup 6 0x35c7a980b108590cce285801d00ba039425e433191f2077450141fd896615ec2008816815f02bc0fe432184a610b201ec03d00920d32185c3470b810c0e17c80370e610c06256817c85cf095c17782f113710b8e32583a885bb00b41b142bd803a320a15bc67317ed0ace1598383070234f2159cb8906fe2e12155cc7d192a0df45ae428f8de20c0a10bc94f18b506ae117821717c903567d8875b01aa06ac78c86f700221fd402e814f056e0dec57c8abb034e2c820d5c75b0fea01744b58381029d0356147875b0fea017406a814f03560e0415541ab80ba1d6c0a787f5051e39dc259830500223ec41bd82b7056606aa15bc01d00ba01d418385d71b0a2f7c11683ba81ab01745a9838106f6315c62880d5060d0a3e7d8805d034a1adc0d48d43051e0fac698428f8eb601740a787f509660c141478013078e0e0469d42b389660c14009828f056637a47a583db09c20fc2159c28f09660c1400986430a0214ec37786610b9e332a147ce77003a12cc182801313920f6c2138c828357320463c83eb1779053e0d58690805700ac27c814e84bb1a6404886ba84b7096c12e82ad046e2a6212ec23504722b1a12dc4cd128608ec55c421b893e152c2a78736838704ec0e1416f82de279c3474211802a00440a741f1a15e0f320f0cabf16622bc454741c9893e0d6c3e0418f987210b20bfc67310ed05164d5842d1032094a09fc9c501b504d614983e48267173c0e340fd80ba170207dc743051e1cfa07cc13d05bd01e6177817880bb03e403c813f01fa12cc02e80fb05ae051401681e305de14f429d81330bce3ddc490850108da198c09a8260828b017448040fb80ba0b7403c405d81f201e407e838d0a16017409d40f9827e03ec0f34079827e03ec0f380fd00f20e3417b850b00ba14ec3b98d0b01f20f2c1ca8ffb10a503e61c68cbf07be120c09180ef978606a460a407981f603f409f84b303ce14ec03c83cb01dd01e607d80fd096604fc0f387f501f204d41a6853d159a1b540a9838100f20ffc0a28b3b08ee3e0439541458a0207843318964826b03f407d8345066603f425983450a7a04d405c861f0b5e10b410d8cca81f303ec09f84b312423ec4182800f0026064c0c7849b093a3d1c7a582bd20e6172407c825d0b9e11641dd8cbe827f03f409f8145068a3b8405c414582fe03f41a6813f028a14f429284b30392140417185770cc606e46d38e150e1e0d3c2af825b0aa5072609f830703730e7c05c413f828a05fc09f80fd071a142c0f8813b1a160606140848282ff04fc0704145828a04fe07d81dd136e31d207ece77071205fc73b853d0a7606e4108809911aa0f5407e835f052e28647f68321039103f6108839f02fe0f5473b850b01fa1ee414c813e81fb06e4108839f013203ec5668e7702fe140c41f898b0e960e4429d853d0a160dd40c080fd15ae2ac419e8a410616054a0c0c7f10f521f0c16181810dd62b3a108c0fb127d07262188152837303ec030417f81f6052e50b8727071239da0a2c1ed01f705fc0a2804700aa007408680fb0ffa078c0a584c50c5a40c20bfc145008e03ec0bf85c9071a14520bfc04700aa007408680fb0ffa3a1c0a281e3011e038430b861f11ba097c0e48607002e0a6c2c68e6d056e084433b824c828b007408680fb008e01543fe817f053e097c0f18189028a42a40dc895c828b011c02a801d021a03ec3fe817f053e078c070814503120acc531903d0866171a159c25700aa0acc2598a5482ff0c040a2804700aa007408680fb0ffa05fc0708273052a366c19883ad13ba17fc81886fb05ce1bcc42e42e7a022171c1a185870d360b9a1d6c04701f60cc41808295008e00741d6849d2062174443682ea875b185430f84b30bb90cc631986068603011c02a801d021a03ec3fe829b04be0c0416f87868603011c00e8055021a03ec3fe829b04ae0c040fb89b712ba24aa180c063028b007408ec10d03c6023c070908681f700740868d89078100fe32081ed03ce00fc27284df09c616441d6811c807f07b40f3803f066216fa01fc5ef007d0366084864101b2235c177829701f61094285853b0a021f540a281391b1a144a06cc1ed06023f5c291848d08e6141c28080d91b1a17ac32c842a891b3f5c291846da0d60516283850108d903ee50b814508de216c07d445da116078a185c59b06150f561cf81e284bb07dc29e853b0a8e3d92020c18f008209721d4c7690a7d0e663de816081030bbc040400781c6001a180c50b02121a9a10dc497093e138c373420b9ea61b8a083cf1d19e102ee7fd80da80a3057405d8050818f12b48374043901a082a00ec047008600dc00e85c1043640c4063838d068a041c01b8e6d0b8210b433a896b15961e6c0b987f8843700dc00e8043018e0e3408386c90f0604563cd896a8087010c10d8641018e1414286801d008e28544f0875f0c6604540f1421b803a1b22021c301006e086c0bb8df500850c0625180c68437007401b85c1085a0c0410d8399085a031c00e83a905ee37247a9824d1039086e10d801d085a37241cc83a9818e00dc083902c84370c0400e80c700aa0ea42aa8f3305ee3d4c10d824d0f710ea62168399868a031c282850d098630e2180c01d018e141428680470c6617d42478398818f011c4e480c7017101de0bb81db03bd01967d8824e803b) (ReplayFast.packedGroup 6 0x309429a8341145201ac065838718c230ac5798c5e819701ac279838f18ce000c02c8ab9034630942528a2906ea007c43e88c7087230dc2f08c6c80d701640358043067a00740a5406b957228a40018c6b070614d40f24023899a017407a8c4c80070164001802300d6052c6af406b959a008c588800310fa01ac2668b91014204946ac80cb19ce10bc0f340cb8006072c0f582e70ef60f14080406b89e6041c63440238086357c07580cb004613646a588c71599008e0218d5f01d6032c035853318d22c440118891159a09643bd40cb80d6010c6af853318d22c440118ce7116a041c3bd406b8086357c0758533162231a40358d4b17222b344638ce71c063a5c225406b98d2010c6af84ad0a662c446ee86fd10fa2b340ca8ded19ce351c03580ca806b010c0a540038006011c5c880eb03620e046af812d1ab2017406f4003972200d46738c69035a357c02c809f10fa2b340e580dd099a06ec73486870cce032400141bb84261dec1738f9281bb31a402c8106806b31a40d68d5f00b22c4400f809f00ce136c569866501ba21f456682a3038a084c75081971a8e340c01a81f2835b017402c887c80ab010c02a814a832b095c35a410796222b346af81071d420c340e28ce70cca2e42083c02f1622008c566887d1a8e041c0d682ff060a0d3424a8e87071619dc33581950416018a0d6cd5f070e2e441658d4a820f01640178483020e354c1a68e8907da3582083c05909062c4443e802f08721c246b08d03044a041c7a983e71a9d041e011805d1abe047c5c88107060102ee23380bb035a240c233888f01b506b602189908303186408a414d8c8e045205dc14d11f202ec20b817b11f2011c3a6814d09ae10b479d86e902bb1f84404880b0f7e1aac38a815c82f7010c22a415d8ac609ec3e4414d808622da05dce7d017504c60218c6e8253010c3c8411980861c7208ac047008637ca07cc043084903563238cb6812f010c2434065863213b40ae404381f20354258853b012e010c03283f90e4903e606a8097008614f429d84b100ca017428088e90bde332c216872481ab03542598097008601941e5872481ab025c021806501aa0d3204ec9830139025e162833d00ca142c18388d5008e24fa032c11500ba019485480f91595019608a853d00ca017419e8389012d04561a2806481f30f2c032409786a2054417983d480cb0194162804300ba06ec2e04065858a0c6c032853b06ed019616280431bd2017436f8dd300ca017416280431bd21b7c6e98097045a1c6c1544097858a3ec4021c05d0a06010c4bf834b10fa140c2848043213a01744bf864707460b1c192850b060e0d2c4c0838d012e04ec10c8e4101f20bcc0a6844f022903e642e81ff02f5025e28185090086427402e897f068a191c1d1853b0b3632a41638a27064a142c183834b05ee0e3420881ad15920cc44b5814f03c60a0c0948097106e0da43d0404380860d2c28581fd071a017426b895506da0fb421b40438a7a14ec02185030a1203e41c6805d0b820d140c088ec81f301742858043071a0452021c53b071a142c183853d07ee28640fe8e0505ee140c284805d0b820d1407c80431ce2044442c88ed07a636343128403003605d409840f99c8a07042cc801907b60462021ce0500ba03e40218c11089a41dc38641818276364461c85a71c6d05ee2ed8d950ea6113c09d879b0301052e0a581c9066601741d3817b0e0507263fd8515206212cc2888ff9025a017417d8b4103920e6c19385c081f303e402e824681f303e425f830b049600bc0f484b300ba0adc06a83450712099c54e85030746260c19042b781f212cc16b830b00ba092c0f482b7071203e402e85bf097e3ecc0f4850b1076018c38d885901b6116c2d2430b956603e2125c0f9003a2aca07cc05d01f2092c0f487b8856f2a7418587f28433017407c824b03d2086415b8307061e0d1c1a588d506220d2c02e85bf11f90c4602e85bf1076036c18886f9072620c2187c21900ba03e412581e90b82011c06a805d0746053c3a480a11d763f6441e42b78432017407c824b03d2011c0df82b70712140c02e84b311aa0e7c1a8815f1592227c728805d15950b16023805d17f50ade023805d01f2092c0f487f510560ecc3a44219825a017407c824b03d212cc0b88219056e1c1c49542b78432017407c824b0589086628a838d096605c47f7812d00ba03e412581e9003a0bdc54e830f11f60ada0c2c01d03cd03e61a9818501f200740f4805d048a13ec17b82190fe50d4e0c280f9003a07a402e8245153903e6259805d0a7603e412285d881f30174122850101f1092648b8888830b092402e82450a7614f42cd818500ba142c680833d0b81092602e824504920b160f48ba6849307a4259805d048a0b14124878705be10cc857892a858b12cc72890371cda017416241e980ba08541a98213072e1e1c0f4806284331dd418542158432085435b8235043e30f21a9c21300ba14ec29e83970b360d4c474818486a714f429d8352858f017447485d9058d0d4e1098352872f01746c540c7895e031a020cee100810e5601683a084430884607413f920604fa1bfcd970862036a1bec39710150dee1098b3715262c842038ac286c72d840d48bae86bf0f2460c434f8c7a0f721a1c63f1fa21f9219ec14701a9035e4928aca8163)) (q (ReplayFast.packedGroup 6 0x15bc45b909b014a1b9c4968b80815b051c02d8427036a16d42d880091eee11c43fa8da3002203a425a8f091cce160c7cd86bf0b36174c83380af121213ec056838301d603347b88278815b28fc0d58216814b0dbc4ab80a480b709fc73386b101e9002602d80090f2a12d47848e67057e032444e80ee80b7399c09d805b0b6a02b202dc05b1632206425a89ab1b4600440748f0904fe03dc1b8836f08a20564736871f076903de15583bd06f206a459a40f5896a26ac40c818e815b12d47338f0901d202b409d805a81d3010c23e40ad815a0acc1c18c1701ea2cd2057c6470925018601b806080cf033c1604055957201540338003151602bc56688c7013224fa02ac0470006019c02a8ad91625019e0338b1300ba21f2033cadf159a21f400180e9160e019c54540e9800603dc545406780ce12e407c4065839624840f5829305de0bc40db8add00c902be19780270952016407481a90a6a0e0c43e8acd01ee0d3458384b908122c2407e84db15be072c4d382a301fe05f433f86830d021a543808655091613542ef85a1015e158c58a40af80b212d402f89ab15d602bc58540ff80b203fc58a843900be088c26640ff8426016411d8225099a02d457540fd83520cbc56680f7160e12e41c18535004e12a45b188910dfa1bfc10986ed0caa150426a85a10ac23a7458a40f9870614d40d480270952136c20c88b5040a1bf41098daf035e3c7c0e282a303ea065c57540f79d420c340e2868d15bd03a6074805903522c4a074c01d0069039e0218fea81c7038c46b804318de41ac214852120be292c06f40e381f2010c07185b50f11038e40480470e82010c07c906b20aa115c321871d02f6157405c8ffb08de1dac07f866d0db20fd206fc90309b902c6021906a815b2d2c5c280f51521015e0038057010b00dc565401f960614d45804007803e015c01b90371cda101405680071a1a00dc566829f050215d4417400780ba00dc5628773008e201c13980370a6a14dc001816b016205dc05386d5010a29d40908006816309cc36a80e314ea0d5c3f0400785b2001a056c7c9003f015c01b90371cda10141498295066a02b470a801e815b011c14982950ffa040c0cf4057806e40dc7368405008e02b46cd805704ae0c341588807052640f403bc05d000614d458981a918d5015e0588037206e02b46cd8e6d098e01dc20285c100ae07fc01b85c1008e10cc00e88071cfa40f468d40b1806e40dc0568e6d098e012420280470b8237c4194895d068a170402484c7065202c450880f681630d6c52440ad806e39b405880ad01d240dc20280f70aba037c07340e982ee076c2fe40e7808e201c3b987c90686055440440df806e40dc73684050162037c00e86c9141e0a0443e40df815a011c0208366815b02c40568037206e011c7d68af506ce007405880ad006e40dc7368405069a015c0ff826301be1b24507885d10f9037e01b90371cda101407b80571f5a2bd46a28201006e39b44a98ed5210a040c27885cf030e070c22980df06c20bdc00d40b1806e39b4058817703b60a4c2fe40b1806e40dc736840505061dcc023880704e602b40f181d31dc20d9c0588189053e1f2407480e313de032433887e08163011c01b90371cda10141b380b90ee6201c1a682f70192039c14f825704be0ae405884cd20721f82073c7730192105c02e8273052a28dc07485b70bfe342c3e3882d08f219c407340ad806e40dc7368405096a03dc0568047021a078c7708366815b125401b82f50716029c05c81771dc236245bf852681530d8c54a40338f3611d43eb401f806e39b481b829f066a01742028047158a1b5456683830ee20e3c00f8535015a11a47ac815312a210cc1a28d44803f00dc36a805d158a027c109837b003e13f4716401f803e017401b8ac507060a7c6148c2f00d213644cf80330cbe19a46d8864f0e0a0d540548e01086a1214121823f10922f143a2896712a202aa07bcbed049d037e023816e81bb00dc6cd829d053616d41a6810c80af37241df842c806f00dc0ad8056814b11042ea405780ae00dc1d286cd014a0e5406e8157005a0bac78a8e511d6a16fc24c838f083e179206ec157005a3c542df85e5087e0a3a02bc02d006e08444d486cd00ae189c3d2843312a9032e084806280d72444511908680470164011806b01fa31aa035c02318ca016455c833f0196318c035800301be037419d40df98ce01ac06f8cdb099a04945aa40df8196318c636802307c6319206ec535019601ac011805915720e1c5aa8a2918c2068c6158c25164e317a065c06b0046319406580dd099a00bc80d8313016e336c24c83db0816037c5058b9481bf31b41f68c6681bb008c632805901ee2ae2065c0cb01ba1332065cc5f0006032c633802318ca01ac66d83ed18d903765aa8c5f0006032c633802318ca016455c833900d603141ce40cb8046319402c8ab9067201d46308b55145214d4615406b80062d5402c8ab9070614d4514806b003e12942108c61070e0792035cb5500060cbc01180591572319c1c2834d145214d40d18c2507861b443348e03061a30da011cb5500b22ae40358c6b008612cc0a58023003a0c4a035c06b0196133406e8c61070e049463340dd8006016455c81a3184a14d41a08a2900d60dd46158c5f068a42a41c88c408197000c02c8ab90346) (ReplayFast.packedGroup 6 0x2f4067c56d0ae638447268056817b17c42ba81090c82059c30385d50b22018c05e80db0d6e20d40678112817b17c432081670b2227bc0b884690aea04240b780630be2038c2ea80bd045608a45e041718aea042403186410be2059c2c885d502e208ac11489ef178105c682185750212018c3db876b13de30143da416f821215d42f886410c0e170c26e857504ed032e2ba80ca820f190408340b18ada15cc72680b082d71c2c5664125808604920b2c57303e1058601a8a0e82bf010c49440a7814e05920adc4f3101d0556021828c829700d43534147806a071a0a0c035030504be021853e825b00d43228de2824f1904298412588f20a2a090c127081901f6412807c823b201402d403f8086017401f410b824a042c02181848217042c02189b68217039402e810b00860e7c6c580a281cb017409080e50bb1042e085812d041a364c104804300ba04740b8805b04ca1de2096c05d01321702085c1250216047402e85c1042204b4097849f09320bdc410412f81ca04bc3508ed2825f010c47a82bc825b01742e08099023a010c2cb86a1025a083c097857d057904be02e826502821de2096c04302e219142a3412580ba048683c85c0823b010c52480430a2a0396021805d01ca016a020cd9b0081042e021805a820f045402d40fb8b223f8200ac2fd07a200545cb40a99782303c0ce8bd2810f3354648819d1afd002605480090086021c34e8c6f0a4641ac4d780fb005a02ec1a3812b1796006424484610dd103ee05480090b8102a600480430d3a03841a68317135e021c2918b7f0542084c4b3815312ce010c2998193061a07140f080a901f60aba054c0a116b606a45d2400980861a744d7845d0859001601a8e67028e042c0048005169a041c0648794801300d425a8f09021602a46d1800f001214d436a8807021b190c394826a821712d47848147006a399c08e810d00aa042c556410d824204740d4810c824304740a380351cce000c60c810b8246042a08ec3830fe904360a380351cce008c240810b8ee6041e1a28e67163e034c38f80b88207415415340a782123aa2032c0a70fe9001e0038064806b001c01a4101800e092207fc00706910276003809c81fb001c2114053800e014a07dc00701f501e60038078807f001c01f40d9800e036207cc0071db1039600380e481ef001c3f940f5800e06fa077c0071be503ae00387fa81d3001c4fa40df800e2fea06ec0070e99035e00383fc81a7001c1da40d1800e075a066c007174d030e0038760817b001c27d40a7800e23da052c00708bd028e0038a9c813f001c1d74099800e206a048c0070c11023e003893e811b001c396408b800e0bea042c0070e9501b6003873080d7001c771405b800e07b202bc00703cd011e0038178806f001c3a0401f800e1d9a00ec73b000f007402d8006803b001c00e803700d639b402b801f0542128c2bf8e0f005e03447ce842d0e65007e035801f000e007402382970f05011e00e800700ae00dc843808f1cda05cc2fe8e0f0e12212a00fc037000e421c0478909003a011c08485b305ea007c27a406b800e05cc01b8df50755002e1a286e2800f001c005805700d60b54036406b80ae007425a8037008e05dc0ed82f11bea13d2003c01d000e01ac005839880d701ac036c003006e01b402a406b801600dc736806b05aa00740bb81db052e17f2035c06b0016202c3b982cd0f7101ae01b801d00ba000c0358535198101de02a800300db06a4011400b803a021402b808b001601b42da80dd0d42018c15d406d803a01747fa800b00da257430283870b7901b6023808500ae01b400e805d0016273c2e5864113b2022c04680371cda40dc1b380b9211e1dac03183d7099a0bdc06183fb0f5d002e02b808b011a021403680371cda007402e8047054205dc0ed8df503be127474e8063100e224c40480770ed6133c0b0835f17b2002c5f1408d803a017405e82570db60a72045c08500ae01b400e8047011605dc0ed82f1011a02f412e8297101205842b387b8811b00dc02b808500da022c0bb8df5008e201c449876b00c6133401b8021003a017404f898b158a1b545698535054a2f8a045c01d00ba011c0f182a10ffa023c29486210a5a31fa036c037206e0074023806d025e029c0bb81e3124a0a6c367861f0c2a172c13881b30761021601b8e6d003a01742e880851026273c51a4085806e39b400e80bd165901ae023878109ed016e08e801c803f00dc03580d31221007601b85c1003a05cc042801f014e3cec0af847e803f021400e80a302e600dc023801f02b2057c048808f011a022c75081df126206f424a849b15922c3c46b851d2062201c05c87eb11260bdc05a891b00b5007e00f801c810b00740b980370f3a021200fc173006e029a00ec01d003e09f43e4401f814a007401b801f03b6150c53387d91b4a217200fc8010149007601b8acb003e007402389b701320d9a00fc0cd003e042c0d480a501ae338c400801f021606a46a08037038a19940a740d7806e011c36480d6819b011c40340af899e202200fc037003d02b662e81a91a85029602b80de80b700dc02d80a51606350467285f71a45029604f8535170e3484134890480b734a429a8d2a8013002423d87f50012051c6d1801101d212d413f84711eee016c2d585b1084e16d40da81fb015a))) (q (q (ReplayFast.packedGroup 6 0x34ec5c28d3d1a7e338425380a28063006c0138001008e003c03282f702620004004829f0ad6035c823831f03a2294a013c00f00ca0bdc0008009012e011c06b401b829a39f4013842d001e006c018802700120d3472e826080630004026806b12f604aa013c01b001e009c1a586cd0d3d009e01385c10036003c013834d001e0c740788e431b560194021838f05ea0bdc07380010012011c0288745141a01cc18482fd05c1009e00d8065001e010c1c782f505ee04c40008345008e009c150803112a2328c6018f6d1a8a38540924031801e019417b801b068a000402389c7004f3bbc078806500860e3c073813104de19d47668447008a1dda00dc01b053e01ac35b896b07e602b200dc04d053e01aa005c3990003019400080bb0016006c013852503ba252c73e80dd0b82105c0ae402783c6000447c401b8016039c00080bb0c8e025c72b8aca80170004032800f05ea002c04b81290746057c19b86388017039c00080bb0b820004032800f05ea0bdc1a2842d1e763bbc33a846b04663b341e9818d00350006032800f05ee0024005817503ba00040138293088602745b4846b00ea2024018870b068a01dc6a280bd0f7100c61498c46804f0004007800b0c9604bc29081dd01c606440138075101620242b180db0696021a013c00b03ba192c09785210322000407181310086162c385816b158a036c2f1880a8003019400782f50016192c0978e4d0a3e14840ee817501c60bdc021811f001214cc19b854d043638ac013857f1eaa02741b28b69052e11140008387032227bc2f4818b1af2019c82d8092804f002c00780650c9604bc0ee82f51c9a086c715854d066e148417b811f06ea084c149909b048606447fd8b8b163e1ac409d8031070e009c1a5818b017e019c054806901563e5a013c04b02a5002e032800f02620bd40708091004e05ec11f82430d6204ec1c3808f079e0a7c138800b0081009e00780e101ce3c1c013834c8123039c0488181019902460a6806502960a7c0738ff701c21f841be8076811f15bc0af4041801e0d343ed8ea1012e0f3a013c0cd05360cdc6f880ec801f0104079800f004e0a7a033c06506ea010c29980bf1ade33a445a8c7a8093037c56240278c9603ba007c085001e25ec079804908660944109806506ea010c2998091151e2afc5988067004e22d40ff8e1515c5019e0328375008614cc0488a8f157e2cc45768e69004e224445a867f09222b8c34a841d03f101260798fec808303cc033400f811e046432580f30082003c1508f3b12060dfa007c00f0092023c02080f30232192c1508d8b1132372409f400f81e615fc021810d001e3a22024c0e7008203cc0328257009203a407c80f521520a1c2bf815508d219d41bf40e981e60194291894b0afd01263dc804104ae08b4024808f02323b8445d404980ca42a402489e506ba00bc6ec404180c203dc079829d00ca03ec0208255025e252c43e864b02020b2407440fb81e60a7456540f781e60a7407a804100c22b2a079c64701df046404740e58b86181c1ec843681bf178c06dc9bd13d6121206cc87d0f762b32067c0430a661b54562898b02b6028c3ae8a988123010c2998b31151e2c7455f84d9044d019605c800900ca1faa039c06f00e60242066c2a10c8e27e415040cb93360152062c0470741030e30581348183010c46c880a800701540d48002817b159c28c807a8163166c1914051808603042ac8fe900363934422805081470e0c1748e02811b20243b981430fc101d67fd88c313dd01ae012870b00d6168403a40898fea0e0c3aa407581b601841f4803b007201d403ec9671b7a03f203ac13100e901ae012806b02623dfc06d80758d9a00b41088fe112cd01ae36680db005a01d4108806b01f6030c20d8f95111501d636680f6804b01540128aff011200d458180750d6e00bc5448b01094a14d448e87050d1201f45828a0115d213a455b407d806a2c0c0128aff011214d448e87050d120bb455b407580aa00940628a89027629d2012c089006a2c0c5448b01094a14d403a86b7004a01540918093011901d602a8075096a00bc71c8af904822ba4544803516062adc10e84fc80eb01d401780a304263e7403e40a3956e2a2401a8b03011213f4046caf9070e1fd203aca890d6e2c1401a8b03156e08c427e8af900ea0fac57d4089806a1e4a033c43301bd014e00985be807f00fc0b0805d007e190414c80ee807f004c320803f006a27644e7860511c23fd449389cb0b9a423c083880501c60bbc1a28053029603cc1cd808a80a700fc009803511c2249c1a289cf020e201436d80e3211e23142e580630b7a15e417a82f702fe028a01fc053002600fc06c8067100a1b6c2bc80cc80cf016c029c013007e1092009c013021602f42ba8103019e039436586a11e52032c08486410c06423c02985e90226019c42b4053918a20d41108b25009e0232009c10b019e02f42ba80e50266033c06f856d1d12004c1ee80bd0196040c2ba81090112014c554877e8113042c2d680bd0aea033c07286cb0d423ca406580b106ce05942f4826d0111033e08580bd0ada15cc2d580cf05be0f34093815101fe234443b40ff819604242ba80b10b6a028c07f81d8821702c402d41039e1a15d408580bd0ada15cc32086cd05ba040a05ec0bd0aea042403183ee817b) (ReplayFast.packedGroup 6 0x1c00a8013042600742f481f7053a008e01682068013001c1098009001e005400e81f70b6a001c1098009001e005400e877b015e011a00ec2e703a2074c03a4013852e3ab2004c00704260054004806300060a5c01182ef0426007401680270a9e004a013c00307c217a200ecd9b042622c447287dd13dd0026003821300c6001c109829d04ae3fec2f440078f72002438580150532007400340219532068c5d9401d8012002e1a280328013002400d86cd003100263dc80150532343c00a8299000e0a4c7564007800601040428ac2800700d401e80070012006c0e280030b8201bc00782131596072c01d4003802a0bbc00d800b05320a4c00f801d05ee000c03b802a80070054178801b00160a641498003000e09340108d9b00310086109801b038a00540048ac50daa00e46ff8a7513160194013401d808e010400e87ef010a1f0c31d816d1fda01fa005c00305e20bbc3dc804900160bdc17a804d007e160c2cd81d503a616e4010404d8f72000c00582f11d3a15fc2a5859b0282074c0318020807700240a7804d00760092024c049000e06a400187e719b6002a024c0070012032c66d80070012015411a821d153d002e00382370015004e17381d100e1001e024854f000e004a024c007016a001c3dc832b0005008600182350071004e38b80131d39001e109800900360054172806100ba08f411f82ef05e20084063800302fa1a143528049000e074c0e880690546399416782d119fe01aa024c0c7001200840244061806a006c0e2821300122b2c0a7828300c101260be80030072012436a868502460b4a035c4130242178c1564061809a00ec035404d8012069c0d28ae71bfe2cda01dc009029e06a46a08dff19c5000e00480028073002403d81a9097500c6523803f1f3500b621e801310d1002600a80610e1600d416e83e9007200ec1a3806d04260cbc0048797000200b40ce8ba51afa359c734867f0d6629e41c8802a805b00d4668808b19a50026385806107d200e401d82dd005a0d1c0368213006a013403584150eaa255404481a7033213f400082f51992382c32486af001200fc414852b1c7200c4072406d80da01cc3dc832b00b101ce3dc80610e16026402683e905ba3b7401d8039011a038402c8235043a02a403980010d421df2046c06b045e0682039c0730fcd022e29a8046810f426c3dc407b978a2f540cd8aaa80e706745e64033806600aa024c0491599003e007807b00e60174031803d00223d543dc802b06b204dc1c380b50c25003e03d807300ba018c01e80111eaa00ac01782f5068a003a03dc01500c6235c039807b0f7a15fc1a58903015a0092041c037050a013c012407b8d5e018a039c43300f601cc031407b886616bc2db808300c6260c17c87b9002a021440280551336058c2ab401f865e007c269806100f60206197808480fb0cac464407b9fda2cba006c00d065901de04d852f02d2308203ac2f101010046008895e80e71abc00a4027839e02c200fc01f004d01c611f8c9280df091410a87b880d31b5c06187b880cf16243dc4065829611bc82088d680b721d400d4057809a01aa00ccee10055004601a801502ea19140968057029623847fa8629077218d45bf8011003201bc5c58bcb13060c54475850e80af005446b8051028e172c02b803f1666090c74e4057806a3a6c82a864502ea0ee409c40339dc2006a018c03108ca00ca00fc3b7003d01461c3803c8003000403e404b80020472003c001000d011e0008806808b0004075404380021b0a020c0010dc100f600080d28067000405240318002027a015c001011500a6000888a804f000445f401b8002015a00ac00100b5003e04a80b704cd002e10e807a80131e5c2df40018002190c07181148003019400781310002006c325812f001233ec108802b0ee60bdc1a586cd1fc227bc06480a880130024032800f0036192c097851f0a420774073800100860b8c2778e2b00e20e3c15a82f51fd21ae423a400980120194007801b0016009c325812f0a4200040148f55018200cc17b82f502a60e1c38b801513dd00a600580650002010c01b802706ea14cc109824300421b54562898b00ee028445a8a751531002600d800b03ba019400782ef0012000417b80d7004e192c0738029049a036436a8a75019d00a600d800b03ba019400782ef0012000417b80d7004e1dac06740278036002c32581dd01ce00041738e570eda0a4c2bf839880170194007801b0c9604bc28f852103ba039c17a84a1004e12ac72b833704060e8c00540279596006c007864b025e04c467d80d506963fec4aa401b80ca003c17a814d0002006c23a8387005226ac35c80268053000400d847500523e040134029829a00040078065003611d41c382f7004e052435c811b018a003c0008009008e3d4c01481cb01a2271c60385fc805304c456582db1a31009e013800110b9009e02c80768037078c00d8065001e010c1c782f50012025c4d58939001e019417a801b012e26ac40c89530a4a0bdc0738009004e1e3c0148ecd12b60c240a2803c8053006c032800f012e206458c8043071e0bd400080090f360dcc08b808c804f01940078043071e0bdc0738001001215ac01483728037003c03282f701ce0004004801b004e00c40238e7d01ae3d4c18f806b005207343cd80430a66)) (q (ReplayFast.packedGroup 4 0x16109876a8007000c62c400180020be4001800501022b0c2688046800b1fac000c00704260014181800d00120bbc17880990696084c02c839502ae056408781110002212405384b51f4e2b942f48967007e215c161843a801b000c00482f105de001c109800506060d2c3668099072a055c0ac8001005a12d420780310bd21dec01485350ed62f1a000c8e506d60002004c0e1000b001c1098009001e00540028b1f0276003400b8f55002201445cc80b8801b084c007813b003a07dc7aa801100a206e400d4009802a0014003821305de0d941788009014e00b425a813d00621aa40e08019093a166c01080131dba00bc44680b3069a016c0064013842600c4009402183a6006a00cc581007e160a004c21305de0d9400480171e4600bc6ec876480130bbc109801d03ee00bc2dc84630699001600a8021000e084c0078009000a017c00b4005868a0bc4109800f03ee16d425a802d000a3aa400c842d00860bdc52c8252804300844538006804300240038213004200fc0098449002d0086004800704260a740a98023002f000c566807d04b6036c0d182391765004e0018acd0ef62ad410f80208013001c10980090026003c00a801d03ee007417880790b6a15fc0f785f10716194c35e842d0326392c00b854d069d004e003821300c6) (ReplayFast.packedGroup 3 0x350002000c00980448007005400180350012000400285c100a61a8402b82750f9900160058044800700d40028003000200440044003806a00040078005006a002400f80410fde00041438002800b005401a800900021abc3b982cd001a001c00284cc8027002400780118b820a2402b400f8696020c004400d8b820a1402b4009801201740004009801200542e0805704fa0a443e486a1101100260238009007e202426782910005002600a8047101618dc01b804f0e160094565827d052200843e488090096019c043855d0baa1f7c08287730b8a1842003c213001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29093 : (runProg 6 (evenMask 217) (s29093,get4 s29093 0) p29093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h98 h104 h106 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4297 u22 22) u48 48) u86 86) u112 112)
  have u81 := (R (R (R (R Z4298 u22 22) u48 48) u86 86) u112 112)
  have u33 := (R (R (R (R Z4299 u22 22) u48 48) u86 86) u112 112)
  have u97 := (R (R (R (R Z4300 u22 22) u48 48) u86 86) u112 112)
  have u12 := (R (R (R (R (R Z4948 u22 22) u48 48) u76 76) u86 86) u112 112)
  have u20 := (R (R (R (R (R Z5204 u22 22) u48 48) u84 84) u86 86) u112 112)
  have u42 := (R (R (R (R (R Z5399 u22 22) u48 48) u86 86) u106 106) u112 112)
  have good : Claims4 f s29093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5406 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1264,(R Z6527 u94 94),Z1264,Z1264⟩,⟨Z2218,(R Z7127 u94 94),Z2218,Z2218⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z272 u22 22),(R (R Z5775 u48 48) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u20 Z1405 20),Z6712,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7271 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3489⟩,⟨⟨(R u12 Z590 12),(R Z6038 u70 70),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6826 u116 116),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2781,(R Z7584 u94 94),Z2781,Z2781⟩,Z3813⟩,⟨⟨(R u20 Z922 20),(R Z6214 u82 82),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u40 Z1939 40),(R Z6974 u70 70),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z3015 u106 106),(R Z7849 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z5112⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5528 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1295,Z6599,Z1295,Z1295⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z7175 u82 82),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u40 Z366 40),(R (R Z5824 u48 48) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6736,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7302,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3589⟩,⟨⟨Z679,(R Z6088 u70 70),Z679,Z679⟩,⟨Z1808,(R Z6860 u116 116),Z1808,Z1808⟩,⟨(R u127 Z2837 127),(R Z7657 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3874⟩,⟨⟨(R u20 Z979 20),(R Z6250 u94 94),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2028 u104 104),(R (R Z7024 u70 70) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3071,(R (R Z5189 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5606,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1324,Z6655,Z1324,Z1324⟩,⟨Z2329,(R Z7218 u82 82),Z2329,Z2329⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5870 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1506,(R Z6760 u82 82),Z1506,Z1506⟩,⟨(R u113 Z2633 113),(R Z7351 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3665⟩,⟨⟨(R u15 Z730 15),(R Z6128 u94 94),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1837 40),(R Z6889 u70 70),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2912,(R Z7685 u116 116),Z2912,Z2912⟩,(R (R (R (R Z4795 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6292,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z7048 u82 82),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,(R Z3122 u116 116),(R (R Z5341 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5707,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1381,Z6683,Z1381,Z1381⟩,⟨(R u42 Z2365 42),(R (R Z7240 u82 82) u94 94),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3373⟩,⟨⟨Z512,Z6007,Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6787,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),Z7430,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3735⟩,⟨⟨(R u79 Z752 79),Z6167,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1906,(R (R Z6915 u70 70) u82 82),Z1906,Z1906⟩,⟨Z2969,(R (R Z7731 u94 94) u116 116),Z2969,Z2969⟩,(R (R Z4890 u48 48) u112 112)⟩,⟨⟨(R u88 Z1228 88),Z6448,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2137 42),Z7102,(R u42 Z2137 42),(R u42 Z2137 42)⟩,Z3194,(R (R (R (R Z5369 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z5413 u22 22) u48 48) u86 86) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1282 u81 81),Z6571,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2225,(R Z7160 u116 116),Z2225,Z2225⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5785 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u12 Z1410 12),(R Z6719 u70 70),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7281 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3496⟩,⟨⟨(R u15 Z634 15),(R Z6056 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1770,(R Z6831 u94 94),Z1770,Z1770⟩,⟨Z2791,Z7611,Z2791,Z2791⟩,Z3830⟩,⟨⟨Z961,(R Z6220 u82 82),Z961,Z961⟩,⟨(R u98 Z1956 98),(R Z6980 u70 70),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u63 Z3025 63),(R (R Z5144 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5540,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1299,Z6610,Z1299,Z1299⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7180 u82 82),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u127 Z3258 127)⟩,⟨⟨Z406,(R (R Z5832 u48 48) u112 112),Z406,Z406⟩,⟨Z1490,Z6744,Z1490,Z1490⟩,⟨(R u49 Z2545 49),(R Z7332 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3614⟩,⟨⟨Z691,(R Z6095 u70 70),Z691,Z691⟩,⟨(R Z1814 u97 97),(R Z6871 u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z2847 127),(R Z7664 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3886⟩,⟨⟨(R u20 Z986 20),Z6264,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u40 Z2034 40),(R (R Z7031 u70 70) u116 116),(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z3096,(R (R Z5317 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5643 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1337 u94 94),(R Z6663 u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2340,(R Z7225 u82 82),Z2340,Z2340⟩,(R u127 Z3297 127)⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z5959,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1513,Z6764,Z1513,Z1513⟩,⟨(R Z2645 u116 116),(R Z7374 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3690⟩,⟨⟨(R u15 Z737 15),Z6140,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1853,(R Z6896 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2940 113),(R Z7707 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4822 u48 48) u112 112)⟩,⟨⟨(R Z1154 u24 24),Z6336,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2090 42),(R Z7052 u82 82),(R u42 Z2090 42),(R u42 Z2090 42)⟩,(R u63 Z3140 63),(R (R (R (R Z5348 u22 22) u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5728 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1388,Z6688,Z1388,Z1388⟩,⟨Z2382,(R (R (R Z7245 u82 82) u94 94) u116 116),Z2382,Z2382⟩,Z3380⟩,⟨⟨(R u79 Z550 79),Z6015,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,Z6806,Z1629,Z1629⟩,⟨(R u113 Z2739 113),Z7463,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3756⟩,⟨⟨(R u79 Z757 79),(R Z6176 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1917,(R Z6923 u70 70),Z1917,Z1917⟩,⟨(R u42 Z2984 42),(R Z7794 u116 116),(R u42 Z2984 42),(R u42 Z2984 42)⟩,(R (R Z4900 u48 48) u112 112)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),Z6474,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u42 Z2143 42),(R Z7107 u94 94),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3198,(R (R Z5374 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5430,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1287 u81 81),Z6583,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2238,Z7165,Z2238,Z2238⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5803 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z6727 u70 70),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u49 Z2518 49),(R Z7286 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3536⟩,⟨⟨(R u79 Z648 79),(R Z6071 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1789 u33 33),(R (R Z6836 u94 94) u116 116),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2801 u86 86),(R Z7631 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3858⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6227 u82 82),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1977,(R (R (R Z6989 u70 70) u94 94) u116 116),Z1977,Z1977⟩,(R u127 Z3050 127),Z5152⟩⟩,⟨⟨⟨Z88,(R (R Z5562 u48 48) u112 112),Z88,Z88⟩,⟨Z1303,Z6616,Z1303,Z1303⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7186 u82 82),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5853 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1494 u94 94),(R Z6748 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2572 113),Z7338,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3620⟩,⟨⟨Z710,(R Z6102 u82 82),Z710,Z710⟩,⟨(R u40 Z1823 40),Z6876,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2855,(R Z7675 u116 116),Z2855,Z2855⟩,Z4763⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6276,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u40 Z2042 40),(R (R Z7035 u70 70) u116 116),(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3109,(R (R Z5329 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5661,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1341,Z6671,Z1341,Z1341⟩,⟨Z2344,(R Z7230 u82 82),Z2344,Z2344⟩,Z3318⟩,⟨⟨Z491,Z5966,Z491,Z491⟩,⟨(R Z1522 u22 22),Z6773,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u20 Z2666 20),(R Z7389 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3696⟩,⟨⟨(R u79 Z744 79),Z6151,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u33 33),(R (R Z6901 u70 70) u82 82),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2952 113),(R Z7723 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4863⟩,⟨⟨(R u88 Z1161 88),(R Z6408 u94 94),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2121,(R Z7057 u94 94),Z2121,Z2121⟩,(R u127 Z3154 127),(R (R Z5354 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5749 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1393,Z6696,Z1393,Z1393⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7260 u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3437⟩,⟨⟨(R u79 Z557 79),Z6023,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1650 88),(R Z6815 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2750,(R Z7487 u116 116),Z2750,Z2750⟩,Z3773⟩,⟨⟨(R u15 Z766 15),(R (R Z6190 u82 82) u94 94),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u97 97),(R Z6930 u70 70),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2998,(R Z7834 u116 116),Z2998,Z2998⟩,(R (R Z5079 u22 22) u86 86)⟩,⟨⟨Z1236,(R Z6484 u116 116),Z1236,Z1236⟩,⟨(R u42 Z2152 42),(R Z7115 u116 116),(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3209,(R (R Z5381 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5510,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1291,(R Z6591 u116 116),Z1291,Z1291⟩,⟨(R u42 Z2245 42),(R Z7170 u116 116),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5811 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1433,(R Z6731 u82 82),Z1433,Z1433⟩,⟨(R u113 Z2527 113),(R (R Z7290 u82 82) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3572⟩,⟨⟨(R u79 Z659 79),(R Z6082 u70 70),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,Z6854,Z1798,Z1798⟩,⟨(R Z2805 u86 86),(R (R Z7640 u94 94) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3863⟩,⟨⟨(R u20 Z972 20),(R Z6232 u82 82),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2022,(R Z7011 u70 70),Z2022,Z2022⟩,(R u127 Z3061 127),(R (R Z5179 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5581 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,Z6624,Z1307,Z1307⟩,⟨Z2318,(R Z7197 u82 82),Z2318,Z2318⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5863 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,(R (R Z6753 u82 82) u94 94),Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z7342,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3649⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z6108,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1827,(R Z6882 u116 116),Z1827,Z1827⟩,⟨(R Z2881 u24 24),Z7681,(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R (R Z4788 u22 22) u86 86)⟩,⟨⟨Z1069,Z6286,Z1069,Z1069⟩,⟨(R (R u40 Z2051 40) u48 48),(R (R Z7042 u82 82) u94 94),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,(R Z3118 u116 116),(R (R (R (R Z5336 u22 22) u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5698 u48 48) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1370,Z6676,Z1370,Z1370⟩,⟨(R u42 Z2353 42),(R (R Z7235 u82 82) u116 116),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3324⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5995,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6777,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7395 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3708⟩,⟨⟨(R u79 Z748 79),(R Z6159 u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,(R (R Z6911 u70 70) u82 82),Z1899,Z1899⟩,⟨(R u113 Z2958 113),(R (R Z7727 u94 94) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4877⟩,⟨⟨Z1181,(R Z6439 u116 116),Z1181,Z1181⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7079 u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3165 127),(R (R Z5363 u22 22) u86 86)⟩⟩,⟨⟨⟨Z262,Z5758,Z262,Z262⟩,⟨(R u12 Z1400 12),(R Z6704 u116 116),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2399 u106 106),(R Z7266 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3458⟩,⟨⟨(R u12 Z581 12),(R Z6031 u70 70),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u98 Z1754 98),Z6821,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2776 u22 22),(R Z7575 u116 116),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3795⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6203 u82 82),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1927 40),(R Z6966 u70 70),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z3009,(R Z7843 u116 116),Z3009,Z3009⟩,(R (R Z5087 u22 22) u86 86)⟩,⟨⟨(R Z1257 u17 17),(R Z6514 u94 94),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2191,(R Z7120 u94 94),Z2191,Z2191⟩,Z3217,(R (R Z5388 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5408 u22 22) u48 48) u86 86) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1265,(R Z6528 u94 94),Z1265,Z1265⟩,⟨Z2219,Z7144,Z2219,Z2219⟩,(R Z3227 u94 94)⟩,⟨⟨(R Z273 u22 22),(R (R Z5779 u48 48) u112 112),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u12 Z1406 12),(R Z6713 u70 70),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7278 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3491⟩,⟨⟨(R u12 Z591 12),(R Z6039 u70 70),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z6827,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2782,(R (R Z7585 u94 94) u116 116),Z2782,Z2782⟩,Z3816⟩,⟨⟨Z934,(R Z6215 u82 82),Z934,Z934⟩,⟨(R u40 Z1940 40),(R Z6977 u70 70),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z3016 u106 106),(R Z7852 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R (R Z5134 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1296,Z6600,Z1296,Z1296⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z7176 u82 82),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u88 Z385 88),Z5825,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1447,(R Z6737 u94 94),Z1447,Z1447⟩,⟨Z2541,(R Z7304 u116 116),Z2541,Z2541⟩,Z3595⟩,⟨⟨Z688,(R (R Z6090 u70 70) u116 116),Z688,Z688⟩,⟨Z1809,Z6862,Z1809,Z1809⟩,⟨(R u127 Z2840 127),Z7658,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3875⟩,⟨⟨(R u20 Z980 20),Z6258,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2029,(R Z7027 u70 70),Z2029,Z2029⟩,Z3085,Z5191⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5613 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1330,Z6656,Z1330,Z1330⟩,⟨Z2330,(R Z7222 u82 82),Z2330,Z2330⟩,(R u127 Z3292 127)⟩,⟨⟨Z455,Z5907,Z455,Z455⟩,⟨Z1507,(R (R Z6761 u82 82) u116 116),Z1507,Z1507⟩,⟨(R u113 Z2634 113),(R Z7352 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3668⟩,⟨⟨(R u15 Z731 15),Z6135,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1838,(R (R Z6890 u70 70) u94 94),Z1838,Z1838⟩,⟨(R u49 Z2920 49),(R Z7686 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R Z1075 u81 81),(R Z6308 u94 94),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z7049 u82 82),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,(R Z3123 u116 116),(R (R Z5342 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5713 u48 48) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1382,Z6684,Z1382,Z1382⟩,⟨(R u42 Z2366 42),(R (R Z7242 u82 82) u94 94),(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3375⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6008,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6788,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),(R Z7431 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3742⟩,⟨⟨(R u79 Z753 79),Z6168,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1907,(R (R Z6916 u70 70) u82 82),Z1907,Z1907⟩,⟨(R u42 Z2977 42),(R Z7732 u94 94),(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6452 u94 94),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u42 Z2139 42),(R Z7104 u116 116),(R u42 Z2139 42),(R u42 Z2139 42)⟩,Z3195,(R (R Z5370 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5414 u22 22) u48 48) u86 86) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1283 u81 81),Z6572,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2229,Z7162,Z2229,Z2229⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5792 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R (R Z6720 u70 70) u94 94),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u49 Z2510 49),(R Z7283 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3517⟩,⟨⟨(R u79 Z645 79),(R (R Z6060 u70 70) u94 94),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1786 u33 33),(R Z6833 u94 94),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2793,Z7618,Z2793,Z2793⟩,Z3832⟩,⟨⟨Z962,(R (R Z6222 u82 82) u116 116),Z962,Z962⟩,⟨Z1958,(R (R Z6983 u70 70) u94 94),Z1958,Z1958⟩,(R u63 Z3037 63),Z5145⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5547 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1300,Z6611,Z1300,Z1300⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z7183 u82 82),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5833 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,(R Z6745 u116 116),Z1491,Z1491⟩,⟨(R u49 Z2546 49),Z7334,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3616⟩,⟨⟨Z693,(R Z6096 u70 70),Z693,Z693⟩,⟨(R Z1815 u97 97),Z6872,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2849 127),Z7665,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R u20 Z990 20),Z6270,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u40 Z2036 40),(R Z7032 u70 70),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3100,(R (R (R (R Z5323 u22 22) u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z5647 u48 48) u112 112),Z139,Z139⟩,⟨(R Z1338 u82 82),(R Z6664 u116 116),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2341,(R Z7226 u82 82),Z2341,Z2341⟩,(R u127 Z3299 127)⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z5960,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨Z1516,Z6767,Z1516,Z1516⟩,⟨(R u20 Z2654 20),Z7383,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3691⟩,⟨⟨(R u15 Z741 15),Z6147,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u98 Z1859 98),(R Z6897 u70 70),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2943 113),(R (R Z7709 u94 94) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4845 u48 48) u112 112)⟩,⟨⟨(R u88 Z1156 88),Z6344,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2093 42),Z7053,(R u42 Z2093 42),(R u42 Z2093 42)⟩,(R u127 Z3151 127),(R (R Z5350 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5739 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1389,(R Z6691 u116 116),Z1389,Z1389⟩,⟨Z2383,(R (R Z7246 u82 82) u94 94),Z2383,Z2383⟩,Z3432⟩,⟨⟨(R u79 Z551 79),Z6016,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),(R Z6807 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2743 113),(R Z7476 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6184 u82 82),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1918 u97 97),(R Z6924 u70 70),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2987,Z7808,Z2987,Z2987⟩,(R (R Z5074 u22 22) u86 86)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z6476,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2146 42),Z7109,(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3199,(R (R (R (R Z5378 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5469 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1288,Z6584,Z1288,Z1288⟩,⟨Z2240,Z7166,Z2240,Z2240⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z340 79),Z5804,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1421,(R (R Z6728 u70 70) u116 116),Z1421,Z1421⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z7287 u82 82) u116 116),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3540⟩,⟨⟨(R u79 Z656 79),(R Z6072 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1791 u33 33),(R Z6837 u94 94),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2802 u86 86),Z7632,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3859⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6228 u82 82),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u40 Z1978 40),(R (R Z6990 u70 70) u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3051 127),(R (R Z5153 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5565,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,(R Z6619 u116 116),Z1304,Z1304⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z7187 u82 82),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3264⟩,⟨⟨(R u65 Z437 65),(R (R Z5857 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1495 u94 94),(R Z6749 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z7339,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3642⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z6103 u82 82),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u40 Z1824 40),(R Z6878 u116 116),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2859,Z7678,Z2859,Z2859⟩,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨Z1063,Z6278,Z1063,Z1063⟩,⟨(R u40 Z2043 40),(R Z7037 u82 82),(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z3110,(R (R Z5331 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5668 u48 48) u112 112),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1343,Z6672,Z1343,Z1343⟩,⟨Z2345,(R Z7232 u82 82),Z2345,Z2345⟩,Z3319⟩,⟨⟨Z502,Z5968,Z502,Z502⟩,⟨(R Z1526 u22 22),Z6774,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u20 Z2667 20),Z7390,(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3697⟩,⟨⟨(R u79 Z745 79),Z6152,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u33 33),(R (R Z6905 u70 70) u82 82),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2953 113),(R (R Z7724 u94 94) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4864 u48 48) u112 112)⟩,⟨⟨(R u88 Z1162 88),Z6420,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2122,Z7063,Z2122,Z2122⟩,(R u127 Z3162 127),(R (R (R (R Z5359 u22 22) u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5751,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1394,Z6699,Z1394,Z1394⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z7262 u82 82) u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3451⟩,⟨⟨(R Z562 u76 76),Z6024,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1655 u94 94),Z6817,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2753,(R Z7567 u94 94),Z2753,Z2753⟩,Z3774⟩,⟨⟨(R u79 Z786 79),(R (R Z6192 u82 82) u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1923 u97 97),(R Z6931 u70 70),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3002,Z7839,Z3002,Z3002⟩,(R (R (R (R Z5084 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨Z1241,Z6488,Z1241,Z1241⟩,⟨(R u42 Z2155 42),Z7116,(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3211,(R (R Z5384 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5517 u48 48) u112 112),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1292,(R Z6592 u116 116),Z1292,Z1292⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z7171 u116 116),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5812 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6732,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2530 113),(R (R Z7291 u82 82) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3575⟩,⟨⟨(R u79 Z660 79),(R Z6083 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1799,Z6855,Z1799,Z1799⟩,⟨(R u63 Z2815 63),(R Z7641 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3864⟩,⟨⟨(R u20 Z973 20),Z6234,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2024 u104 104),(R Z7012 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3062 127),(R (R Z5183 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5582 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1308,Z6627,Z1308,Z1308⟩,⟨Z2326,(R (R Z7199 u82 82) u116 116),Z2326,Z2326⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5864 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1501,(R Z6756 u82 82),Z1501,Z1501⟩,⟨(R u49 Z2598 49),(R Z7348 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3651⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z6112,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1828,Z6883,Z1828,Z1828⟩,⟨(R u88 Z2889 88),(R Z7682 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R (R Z4789 u22 22) u86 86)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6288,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z7044 u82 82),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,(R Z3119 u116 116),(R (R Z5337 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5702 u48 48) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1371,(R Z6679 u116 116),Z1371,Z1371⟩,⟨(R u42 Z2354 42),(R Z7236 u82 82),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3326⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5996,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6778,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),(R Z7396 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3716⟩,⟨⟨(R u79 Z749 79),(R Z6160 u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,(R (R Z6912 u70 70) u82 82),Z1900,Z1900⟩,⟨Z2961,(R Z7728 u94 94),Z2961,Z2961⟩,Z4878⟩,⟨⟨(R u88 Z1216 88),Z6443,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7095,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3166 127),(R (R Z5364 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5763,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1401,(R Z6707 u116 116),Z1401,Z1401⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7267 u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3460⟩,⟨⟨(R u12 Z586 12),(R Z6032 u70 70),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u98 Z1757 98),Z6823,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2777 u22 22),Z7576,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3799⟩,⟨⟨(R u20 Z878 20),(R Z6204 u82 82),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u40 Z1928 40),(R (R Z6968 u70 70) u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z3012 u106 106),Z7845,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z5088⟩,⟨⟨(R Z1259 u17 17),(R (R Z6522 u94 94) u116 116),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2212,(R Z7123 u94 94),Z2212,Z2212⟩,Z3220,(R (R (R (R Z5393 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5410 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1268,(R Z6531 u94 94),Z1268,Z1268⟩,⟨Z2223,Z7158,Z2223,Z2223⟩,(R Z3228 u94 94)⟩,⟨⟨Z300,(R (R Z5783 u48 48) u112 112),Z300,Z300⟩,⟨(R u20 (R u12 Z1408 12) 20),(R (R Z6714 u70 70) u82 82),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7279 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3493⟩,⟨⟨(R u15 Z621 15),(R Z6040 u70 70),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z6828,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2787,(R Z7587 u94 94),Z2787,Z2787⟩,Z3817⟩,⟨⟨Z935,(R Z6216 u82 82),Z935,Z935⟩,⟨Z1944,(R Z6978 u70 70),Z1944,Z1944⟩,(R Z3017 u106 106),Z5135⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5532,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1297,Z6607,Z1297,Z1297⟩,⟨(R u12 Z2262 12),(R (R Z7177 u82 82) u94 94),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u88 Z396 88),(R (R Z5828 u48 48) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1452,Z6742,Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z7320,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3602⟩,⟨⟨Z689,(R (R Z6091 u70 70) u116 116),Z689,Z689⟩,⟨(R Z1812 u97 97),Z6869,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u127 Z2841 127),Z7659,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3879⟩,⟨⟨(R u20 Z984 20),Z6260,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u40 Z2031 40),(R (R Z7028 u70 70) u116 116),(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z3086,Z5192⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5621 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6659,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2338,(R Z7223 u82 82),Z2338,Z2338⟩,(R u127 Z3294 127)⟩,⟨⟨Z459,(R Z5955 u70 70),Z459,Z459⟩,⟨Z1510,(R Z6762 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z7365,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3670⟩,⟨⟨(R u15 Z734 15),Z6136,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u98 Z1846 98),(R Z6892 u70 70),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2921 49),(R Z7700 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4798 u22 22) u86 86)⟩,⟨⟨Z1129,Z6330,Z1129,Z1129⟩,⟨Z2083,(R (R Z7050 u82 82) u116 116),Z2083,Z2083⟩,Z3124,(R (R Z5344 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,Z5715,Z194,Z194⟩,⟨Z1383,Z6686,Z1383,Z1383⟩,⟨(R u42 Z2367 42),(R (R Z7243 u82 82) u94 94),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3376⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6011,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1606,Z6789,Z1606,Z1606⟩,⟨(R u113 Z2733 113),Z7432,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3746⟩,⟨⟨(R u79 Z754 79),(R Z6170 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R Z6920 u70 70),Z1911,Z1911⟩,⟨Z2978,Z7787,Z2978,Z2978⟩,(R (R Z4898 u48 48) u112 112)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6459,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u42 Z2140 42),Z7105,(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3196,(R (R Z5371 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5415 u22 22) u86 86),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1285 u81 81),Z6579,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2236,Z7163,Z2236,Z2236⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z331 79),Z5793,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u20 Z1412 20),(R Z6725 u70 70),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2514 49),(R (R Z7284 u82 82) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3521⟩,⟨⟨(R u79 Z646 79),(R Z6067 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1787 u33 33),(R Z6834 u94 94),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2796,Z7626,Z2796,Z2796⟩,Z3847⟩,⟨⟨Z963,(R (R Z6223 u82 82) u116 116),Z963,Z963⟩,⟨(R u98 Z1967 98),(R (R Z6984 u70 70) u94 94),(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u127 Z3045 127),Z5146⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5548,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1301,Z6612,Z1301,Z1301⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z7184 u82 82),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5834 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,Z6746,Z1492,Z1492⟩,⟨(R u49 Z2548 49),Z7335,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3618⟩,⟨⟨Z694,(R Z6099 u70 70),Z694,Z694⟩,⟨(R Z1817 u97 97),Z6874,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2850 127),Z7666,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4754⟩,⟨⟨Z1023,Z6272,Z1023,Z1023⟩,⟨(R u40 Z2037 40),(R Z7033 u70 70),(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3101,(R (R Z5327 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5659 u48 48) u112 112),Z141,Z141⟩,⟨(R (R Z1339 u82 82) u94 94),Z6667,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2342,(R (R Z7227 u82 82) u94 94),Z2342,Z2342⟩,(R Z3316 u112 112)⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z5963 u82 82),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1519,(R Z6768 u94 94),Z1519,Z1519⟩,⟨(R u20 Z2657 20),(R Z7385 u116 116),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3692⟩,⟨⟨(R u79 Z742 79),Z6148,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6898 u70 70) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2946 113),(R Z7718 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R u88 Z1158 88),Z6347,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,Z7055,Z2095,Z2095⟩,(R u127 Z3152 127),(R (R Z5351 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5743 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1390,(R Z6692 u116 116),Z1390,Z1390⟩,⟨Z2384,(R (R Z7247 u82 82) u94 94),Z2384,Z2384⟩,Z3433⟩,⟨⟨(R u79 Z555 79),(R Z6019 u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),Z6813,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2744 113),Z7479,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z6186 u82 82),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1919 u97 97),(R Z6927 u70 70),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2992,(R Z7809 u116 116),Z2992,Z2992⟩,(R (R Z5077 u22 22) u86 86)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z6482 u116 116),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u42 Z2148 42),Z7113,(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3200,(R (R Z5379 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5499 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1289,Z6587,Z1289,Z1289⟩,⟨Z2241,(R Z7167 u116 116),Z2241,Z2241⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5807 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1424,(R Z6729 u70 70),Z1424,Z1424⟩,⟨(R u113 Z2525 113),(R Z7288 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3553⟩,⟨⟨(R u79 Z657 79),(R Z6079 u70 70),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1796,(R Z6838 u94 94),Z1796,Z1796⟩,⟨(R Z2803 u86 86),(R Z7638 u94 94),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3860⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6230 u82 82),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2015,(R Z7004 u70 70),Z2015,Z2015⟩,(R u127 Z3056 127),(R (R Z5161 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5573 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1305,(R Z6620 u116 116),Z1305,Z1305⟩,⟨Z2295,(R Z7190 u82 82),Z2295,Z2295⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z5858 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1496 u94 94),(R Z6751 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z7340 u116 116),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3644⟩,⟨⟨(R Z719 u70 70),(R Z6104 u82 82),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u40 Z1825 40),Z6879,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u40 Z2871 40),(R Z7679 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R (R Z4785 u22 22) u86 86)⟩,⟨⟨Z1064,(R Z6282 u116 116),Z1064,Z1064⟩,⟨(R u40 Z2046 40),(R Z7040 u82 82),(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z3113,(R (R Z5334 u22 22) u86 86)⟩⟩,⟨⟨⟨Z174,(R (R Z5676 u48 48) u112 112),Z174,Z174⟩,⟨Z1366,Z6674,Z1366,Z1366⟩,⟨Z2347,(R Z7233 u82 82),Z2347,Z2347⟩,Z3320⟩,⟨⟨(R Z506 u76 76),(R Z5987 u94 94),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6775,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2668,Z7391,Z2668,Z2668⟩,Z3701⟩,⟨⟨(R u79 Z746 79),Z6155,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u33 33),(R (R (R Z6906 u70 70) u82 82) u94 94),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2955 113),(R Z7725 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4868⟩,⟨⟨(R u88 Z1165 88),Z6430,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2125,(R Z7065 u116 116),Z2125,Z2125⟩,(R u127 Z3163 127),(R (R Z5360 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5752,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u20 Z1396 20),Z6700,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7263 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3454⟩,⟨⟨(R u12 Z579 12),Z6027,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u98 Z1750 98),(R Z6818 u94 94),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2767,Z7570,Z2767,Z2767⟩,Z3793⟩,⟨⟨(R u79 Z787 79),(R Z6199 u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1924,(R Z6941 u70 70),Z1924,Z1924⟩,⟨Z3004,(R Z7840 u116 116),Z3004,Z3004⟩,(R (R Z5085 u22 22) u86 86)⟩,⟨⟨Z1242,(R Z6504 u94 94),Z1242,Z1242⟩,⟨(R u42 (R Z2162 u34 34) 42),Z7117,(R u42 (R Z2162 u34 34) 42),(R u42 (R Z2162 u34 34) 42)⟩,Z3214,(R (R (R (R Z5386 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5519,Z35,Z35⟩,⟨Z1293,Z6595,Z1293,Z1293⟩,⟨(R u12 Z2251 12),Z7172,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u127 Z3252 127)⟩,⟨⟨Z349,(R (R Z5813 u48 48) u112 112),Z349,Z349⟩,⟨(R (R Z1444 u76 76) u84 84),Z6733,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2531 113),(R Z7292 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3577⟩,⟨⟨Z669,(R Z6084 u70 70),Z669,Z669⟩,⟨Z1800,Z6858,Z1800,Z1800⟩,⟨(R u63 Z2826 63),(R Z7642 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3866⟩,⟨⟨(R u20 Z974 20),Z6242,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2025 u104 104),(R (R Z7013 u70 70) u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3063 127),(R (R Z5187 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5583 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1317,Z6628,Z1317,Z1317⟩,⟨Z2327,(R Z7215 u82 82),Z2327,Z2327⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5865 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R Z6758 u82 82),Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R Z7349 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3661⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z6120,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u40 Z1835 40),(R (R Z6884 u70 70) u82 82),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u88 Z2900 88),Z7683,(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R (R Z4790 u22 22) u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6290,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u40 Z2053 40),(R Z7045 u82 82),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3120,(R (R Z5339 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5704 u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1375,(R Z6680 u116 116),Z1375,Z1375⟩,⟨(R u42 Z2355 42),(R Z7237 u82 82),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3327⟩,⟨⟨(R Z510 u106 106),Z5999,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6781,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),Z7422,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3718⟩,⟨⟨(R u79 Z750 79),Z6163,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,(R (R Z6913 u70 70) u82 82),Z1901,Z1901⟩,⟨Z2965,(R Z7729 u94 94),Z2965,Z2965⟩,(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R u88 Z1217 88),Z6444,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7096 u94 94),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3175,(R (R Z5367 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5764 u48 48) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z6708 u116 116),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2401,(R Z7268 u82 82),Z2401,Z2401⟩,Z3463⟩,⟨⟨(R u12 Z588 12),(R (R Z6035 u70 70) u82 82),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z6824,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R Z2778 u22 22),Z7577,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3810⟩,⟨⟨(R (R Z889 u17 17) u22 22),(R Z6211 u82 82),(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨Z1934,(R Z6970 u70 70),Z1934,Z1934⟩,⟨Z3013,(R Z7846 u116 116),Z3013,Z3013⟩,Z5102⟩,⟨⟨(R Z1260 u17 17),(R (R Z6523 u94 94) u116 116),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2214,(R (R Z7125 u94 94) u116 116),Z2214,Z2214⟩,Z3224,(R (R (R (R Z5404 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5412 u22 22) u48 48) u86 86) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1273,(R Z6532 u94 94),Z1273,Z1273⟩,⟨Z2224,Z7159,Z2224,Z2224⟩,(R Z3229 u94 94)⟩,⟨⟨(R u15 Z308 15),(R (R Z5784 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u20 Z1409 20),(R Z6715 u70 70),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7280 u82 82) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3495⟩,⟨⟨(R u15 Z622 15),(R Z6043 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R Z6830 u94 94),Z1765,Z1765⟩,⟨Z2790,Z7604,Z2790,Z2790⟩,Z3823⟩,⟨⟨Z960,(R Z6219 u82 82),Z960,Z960⟩,⟨(R u98 Z1955 98),(R (R Z6979 u70 70) u116 116),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u63 Z3024 63),Z5136⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5538 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1298,Z6608,Z1298,Z1298⟩,⟨Z2276,(R Z7179 u82 82),Z2276,Z2276⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5829,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1470,Z6743,Z1470,Z1470⟩,⟨(R u49 Z2543 49),Z7331,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3613⟩,⟨⟨Z690,(R (R Z6092 u70 70) u116 116),Z690,Z690⟩,⟨(R Z1813 u97 97),Z6870,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u127 Z2846 127),Z7662,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3881⟩,⟨⟨(R u20 Z985 20),Z6262,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u40 Z2033 40),(R Z7029 u70 70),(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z3094,(R (R Z5315 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5628 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6660,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2339,(R (R Z7224 u82 82) u116 116),Z2339,Z2339⟩,(R u127 Z3295 127)⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z5956 u70 70),(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨Z1512,(R Z6763 u82 82),Z1512,Z1512⟩,⟨(R u113 Z2636 113),Z7372,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3689⟩,⟨⟨(R u15 Z735 15),Z6139,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u98 Z1848 98),(R Z6895 u70 70),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2932 49),(R (R Z7702 u94 94) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4816⟩,⟨⟨(R Z1153 u24 24),Z6332,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2084 42),(R Z7051 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u63 Z3128 63),(R (R Z5346 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5721 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1387,Z6687,Z1387,Z1387⟩,⟨(R Z2372 u48 48),(R (R Z7244 u82 82) u94 94),(R Z2372 u48 48),(R Z2372 u48 48)⟩,Z3378⟩,⟨⟨(R u15 Z531 15),Z6012,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1627 u24 24),(R Z6790 u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),(R (R Z7441 u94 94) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3749⟩,⟨⟨(R u79 Z755 79),(R Z6172 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R (R Z6921 u70 70) u94 94),Z1912,Z1912⟩,⟨(R u42 Z2981 42),(R Z7788 u116 116),(R u42 Z2981 42),(R u42 Z2981 42)⟩,(R (R Z4899 u48 48) u112 112)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6464,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u42 Z2142 42),Z7106,(R u42 Z2142 42),(R u42 Z2142 42)⟩,Z3197,(R (R Z5372 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5417 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1286 u81 81),Z6580,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2237,(R Z7164 u116 116),Z2237,Z2237⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z334 79),Z5802,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u12 Z1413 12),(R Z6726 u70 70),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2515 49),(R Z7285 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3524⟩,⟨⟨(R u79 Z647 79),(R Z6068 u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1788 u33 33),(R Z6835 u94 94),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2800,Z7629,Z2800,Z2800⟩,Z3854⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z6224 u82 82) u116 116),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z6987 u70 70) u94 94),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,(R u127 Z3049 127),Z5149⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5555 u48 48) u112 112),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1302,Z6615,Z1302,Z1302⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7185 u82 82) u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z426 1),Z5836,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,Z6747,Z1493,Z1493⟩,⟨(R u49 Z2550 49),Z7337,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3619⟩,⟨⟨Z704,(R Z6100 u70 70),Z704,Z704⟩,⟨Z1818,(R Z6875 u116 116),Z1818,Z1818⟩,⟨(R u127 Z2852 127),Z7673,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4762⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6274,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u40 Z2040 40),(R (R Z7034 u70 70) u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3107,(R (R Z5328 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z5660,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R Z1340 u82 82) u94 94),Z6668,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2343,(R Z7229 u82 82),Z2343,Z2343⟩,Z3317⟩,⟨⟨(R u42 Z478 42),(R Z5964 u82 82),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R Z1521 u22 22),Z6771,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u20 Z2665 20),Z7388,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3694⟩,⟨⟨(R u79 Z743 79),Z6150,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u33 33),(R Z6899 u70 70),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2947 113),(R (R Z7720 u94 94) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4859⟩,⟨⟨(R u88 Z1159 88),Z6404,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2109 u33 33),Z7056,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3153 127),(R (R Z5352 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5747 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1392,Z6695,Z1392,Z1392⟩,⟨Z2394,(R Z7257 u82 82),Z2394,Z2394⟩,Z3434⟩,⟨⟨(R u79 Z556 79),(R Z6020 u116 116),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1649 88),Z6814,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2745 113),(R Z7480 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3767⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z6188 u82 82),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1920 u97 97),(R (R Z6929 u70 70) u116 116),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2995,Z7810,Z2995,Z2995⟩,(R (R Z5078 u22 22) u86 86)⟩,⟨⟨Z1235,(R Z6483 u116 116),Z1235,Z1235⟩,⟨(R u42 Z2149 42),Z7114,(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3208,(R (R Z5380 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1290,Z6588,Z1290,Z1290⟩,⟨Z2242,Z7168,Z2242,Z2242⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z343 79),Z5808,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1427,(R Z6730 u70 70),Z1427,Z1427⟩,⟨(R u113 Z2526 113),(R Z7289 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3557⟩,⟨⟨(R u79 Z658 79),(R Z6080 u70 70),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1797,Z6851,Z1797,Z1797⟩,⟨(R Z2804 u86 86),(R Z7639 u94 94),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3861⟩,⟨⟨(R Z969 u81 81),(R Z6231 u82 82),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2016,(R (R Z7006 u70 70) u116 116),Z2016,Z2016⟩,(R u127 Z3057 127),(R (R Z5168 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5577 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1306,Z6623,Z1306,Z1306⟩,⟨Z2300,(R (R Z7191 u82 82) u94 94),Z2300,Z2300⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5859 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1497 u94 94),(R Z6752 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2594,Z7341,Z2594,Z2594⟩,Z3645⟩,⟨⟨(R Z720 u94 94),Z6106,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1826,(R Z6881 u116 116),Z1826,Z1826⟩,⟨(R u40 Z2873 40),Z7680,(R u40 Z2873 40),(R u40 Z2873 40)⟩,(R (R Z4787 u22 22) u86 86)⟩,⟨⟨Z1065,(R Z6284 u116 116),Z1065,Z1065⟩,⟨(R u40 Z2049 40),(R Z7041 u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3116,(R (R Z5335 u22 22) u86 86)⟩⟩,⟨⟨⟨Z180,(R (R Z5694 u48 48) u112 112),Z180,Z180⟩,⟨Z1369,Z6675,Z1369,Z1369⟩,⟨Z2348,(R Z7234 u82 82),Z2348,Z2348⟩,Z3321⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5988 u94 94),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6776 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R Z7392 u116 116),Z2700,Z2700⟩,Z3703⟩,⟨⟨(R u79 Z747 79),Z6156,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1897 u33 33),(R (R Z6908 u70 70) u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2956 113),(R Z7726 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4872 u48 48) u112 112)⟩,⟨⟨Z1167,Z6431,Z1167,Z1167⟩,⟨(R (R Z2130 u97 97) u106 106),Z7067,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3164 127),(R (R Z5361 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z5757 u48 48) u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u12 Z1397 12),(R Z6703 u116 116),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2398 u112 112),(R Z7264 u82 82),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3456⟩,⟨⟨(R u12 Z580 12),Z6028,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u98 Z1751 98),Z6820,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2774,Z7573,Z2774,Z2774⟩,Z3794⟩,⟨⟨(R u79 Z792 79),(R Z6200 u82 82),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1926 40),(R (R Z6943 u70 70) u116 116),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z3006,(R Z7841 u116 116),Z3006,Z3006⟩,(R (R Z5086 u22 22) u86 86)⟩,⟨⟨Z1247,(R Z6512 u94 94),Z1247,Z1247⟩,⟨Z2189,(R Z7119 u94 94),Z2189,Z2189⟩,Z3215,(R (R Z5387 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5520,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1294,Z6596,Z1294,Z1294⟩,⟨(R u12 Z2252 12),(R Z7173 u82 82),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u127 Z3253 127)⟩,⟨⟨Z353,Z5815,Z353,Z353⟩,⟨(R (R Z1445 u76 76) u84 84),Z6735,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),Z7295,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3579⟩,⟨⟨Z671,(R Z6087 u70 70),Z671,Z671⟩,⟨Z1801,Z6859,Z1801,Z1801⟩,⟨(R u127 Z2834 127),Z7655,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3868⟩,⟨⟨(R u20 Z978 20),Z6246,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2027 u104 104),(R Z7022 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3068,(R (R Z5188 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5604 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1318,Z6654,Z1318,Z1318⟩,⟨Z2328,(R (R Z7216 u82 82) u94 94),Z2328,Z2328⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5869 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,(R Z6759 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2632 113),(R (R Z7350 u94 94) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3663⟩,⟨⟨(R u15 Z727 15),Z6124,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1836 40),(R Z6885 u70 70),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7684,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R (R Z4793 u22 22) u86 86)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6291,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z7047 u82 82),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,(R Z3121 u116 116),(R (R Z5340 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5706,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1376,Z6682,Z1376,Z1376⟩,⟨Z2358,(R (R Z7239 u82 82) u94 94),Z2358,Z2358⟩,Z3372⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z6000,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6782 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),Z7429,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3719⟩,⟨⟨(R u79 Z751 79),Z6164,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,(R (R (R Z6914 u70 70) u82 82) u116 116),Z1905,Z1905⟩,⟨(R u42 Z2968 42),(R (R Z7730 u94 94) u116 116),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z4880⟩,⟨⟨(R u88 Z1218 88),Z6446,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2135 u97 97),Z7098,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3177,(R (R Z5368 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z271 u22 22),Z5765,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u12 Z1404 12),Z6711,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7269 u82 82) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3488⟩,⟨⟨(R u12 Z589 12),(R (R Z6036 u70 70) u82 82),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z6825,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R Z2779 u22 22),(R Z7583 u94 94),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3811⟩,⟨⟨Z917,(R Z6212 u82 82),Z917,Z917⟩,⟨(R u40 Z1938 40),(R (R Z6971 u70 70) u94 94),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R Z3014 u106 106),(R Z7847 u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R (R Z5111 u48 48) u112 112)⟩,⟨⟨Z1262,(R (R Z6524 u94 94) u116 116),Z1262,Z1262⟩,⟨Z2217,(R Z7126 u94 94),Z2217,Z2217⟩,(R Z3225 u94 94),(R (R Z5405 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29093 ok29093)
